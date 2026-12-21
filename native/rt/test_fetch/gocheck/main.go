// What Go's net/http and net/url make of the lines of gen.py, in the words of harness.c:
//
//	gocheck answers < FILE     METHOD end bytes: an HTTP answer through a connection in memory
//	gocheck urls < FILE        an address
//	gocheck dns SERVER < FILE  a name, asked of one DNS server with a timeout of 1 s (Go's own resolver)
//
// The client is set up and read as in runtime/web.go, fetchNow.
package main

import (
	"bufio"
	"bytes"
	"cmp"
	"context"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"net/url"
	"os"
	"slices"
	"strings"
	"sync"
	"time"
)

type conn struct {
	r    *bytes.Reader
	end  error
	sent chan bool
	once sync.Once
}

func (c *conn) Read(p []byte) (int, error) {
	<-c.sent // a server answers a request
	n, err := c.r.Read(p)
	if err != nil {
		err = c.end
	}
	return n, err
}
func (c *conn) Write(p []byte) (int, error)      { c.once.Do(func() { close(c.sent) }); return len(p), nil }
func (c *conn) Close() error                     { c.once.Do(func() { close(c.sent) }); return nil }
func (c *conn) LocalAddr() net.Addr              { return &net.TCPAddr{} }
func (c *conn) RemoteAddr() net.Addr             { return &net.TCPAddr{} }
func (c *conn) SetDeadline(time.Time) error      { return nil }
func (c *conn) SetReadDeadline(time.Time) error  { return nil }
func (c *conn) SetWriteDeadline(time.Time) error { return nil }

func hx(s string) string { return cmp.Or(hex.EncodeToString([]byte(s)), "-") }

func un(s string) string {
	b, _ := hex.DecodeString(strings.TrimPrefix(s, "-"))
	return string(b)
}

const limit = 10 << 20

func answer(line string) string {
	f := strings.Split(line, " ")
	ends := map[string]error{"0": io.EOF, "1": io.ErrUnexpectedEOF, "2": errors.New("read tcp L->R: read: connection reset by peer")}
	c := &conn{r: bytes.NewReader([]byte(un(f[2]))), end: ends[f[1]], sent: make(chan bool)}
	t := &http.Transport{DialContext: func(context.Context, string, string) (net.Conn, error) { return c, nil }}
	defer t.CloseIdleConnections()
	cl := &http.Client{Transport: t, CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
	r, _ := http.NewRequest(f[0], "http://h/", strings.NewReader("body"))
	res, err := cl.Do(r)
	if err == nil {
		var b []byte
		b, err = io.ReadAll(io.LimitReader(res.Body, limit+1))
		res.Body.Close()
		if err == nil && len(b) > limit {
			return "ERR " + hx("the answer is larger than 10 MB")
		}
		if err == nil {
			out := []string{"OK", fmt.Sprint(res.StatusCode), hx(res.Header.Get("Content-Type")), hx(string(b))}
			keys := []string{}
			for k := range res.Header {
				keys = append(keys, k)
			}
			slices.Sort(keys)
			for _, k := range keys {
				out = append(out, hx(k), hx(strings.Join(res.Header[k], ", ")))
			}
			return strings.Join(out, " ")
		}
	}
	var ue *url.Error
	if errors.As(err, &ue) {
		err = ue.Err
	}
	return "ERR " + hx(err.Error())
}

func address(line string) string {
	u, err := url.Parse(un(line))
	if err != nil || u.Scheme == "" || u.Host == "" {
		return "NO"
	}
	r, err := http.NewRequest("GET", un(line), nil)
	if err != nil {
		return "BAD " + err.Error()
	}
	var b bytes.Buffer
	if err := r.Write(&b); err != nil {
		return "WRITE " + err.Error()
	}
	head := strings.TrimSuffix(b.String(), "\r\n") + "Accept-Encoding: gzip\r\n\r\n"
	user := "0"
	if u.User != nil {
		pw, _ := u.User.Password()
		user = hx(u.User.Username() + ":" + pw)
	}
	return strings.Join([]string{hx(u.Scheme), hx(head), hx(u.Hostname()), hx(u.Port()), user}, " ")
}

func lookup(name, server string) string {
	r := &net.Resolver{PreferGo: true, Dial: func(ctx context.Context, network, _ string) (net.Conn, error) {
		return (&net.Dialer{}).DialContext(ctx, network, server)
	}}
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	as, err := r.LookupIPAddr(ctx, name)
	if err != nil { // the resolver names the server of /etc/resolv.conf
		var de *net.DNSError
		if errors.As(err, &de) && de.Server != "" {
			de.Server = server
		}
		return name + " ERR " + err.Error()
	}
	out := name
	for _, a := range as {
		if a.IP.To4() == nil {
			out += " [" + a.String() + "]"
		} else {
			out += " " + a.String()
		}
	}
	return out
}

func main() {
	log.SetOutput(io.Discard)
	in := bufio.NewReaderSize(os.Stdin, 1<<20)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for {
		line, err := in.ReadString('\n')
		if err != nil {
			return
		}
		line = strings.TrimSuffix(line, "\n")
		if os.Args[1] == "dns" {
			fmt.Fprintln(out, lookup(line, os.Args[2]))
		} else if os.Args[1] == "urls" {
			fmt.Fprintln(out, address(line))
		} else {
			fmt.Fprintln(out, answer(line))
		}
	}
}
