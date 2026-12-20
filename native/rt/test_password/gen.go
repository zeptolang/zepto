//go:build ignore

// Cases for harness.c, and the check of its hashes. run.sh puts hash_password_ and check_password_, cut out of
// runtime/web.go as they are, next to this file (reference.go).
//
//	gen cases N SEED >cases     gen verify <made     gen bench
package main

import (
	"bufio"
	"crypto/pbkdf2"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"math/rand/v2"
	"os"
	"strconv"
	"strings"
	"time"
)

func hashed(key string, f func() string) string { return f() }
func fail(m string)                             { panic(m) }

// Known keys of PBKDF2-HMAC-SHA256: password, salt, rounds, the first 32 bytes.
var vectors = [][4]string{
	{"passwd", "salt", "1", "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc"}, // RFC 7914
	{"Password", "NaCl", "80000", "4ddcd8f60b98be21830cee5ef22701f9641a4418d04c0414aeff08876b34ab56"},
	{"password", "salt", "1", "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"},
	{"password", "salt", "2", "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"},
	{"password", "salt", "4096", "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a"},
	{"passwordPASSWORDpassword", "saltSALTsaltSALTsaltSALTsaltSALTsalt", "4096", "348c89dbcbd32b2f32d814b8116e84cf2b17347ebc1800181c4e2a1fb8dd53e1"},
}

func main() {
	switch os.Args[1] {
	case "cases":
		n, _ := strconv.Atoi(os.Args[2])
		seed, _ := strconv.Atoi(os.Args[3])
		cases(n, rand.New(rand.NewPCG(uint64(seed), 7)))
	case "verify":
		verify()
	case "bench":
		best := time.Hour
		for range 20 {
			t := time.Now()
			hash_password_("password1")
			best = min(best, time.Since(t))
		}
		fmt.Printf("Go: one hash of %d rounds %.1f ms (best of 20)\n", passwordRounds, best.Seconds()*1e3)
	}
}

func cases(n int, r *rand.Rand) {
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	for _, v := range vectors {
		fmt.Fprintf(w, "K %x %x %s %s\n", v[0], v[1], v[2], v[3])
	}
	bytes := func(n int) string {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(r.Uint32())
		}
		return string(b)
	}
	password := func() string {
		switch r.IntN(6) {
		case 0:
			return bytes(60 + r.IntN(10)) // around the length of a block
		case 1:
			return bytes(r.IntN(400))
		case 2:
			return []string{"", "a", "password1", "пароль", "\x00", strings.Repeat("x", 64), strings.Repeat("x", 65), strings.Repeat("y", 5000)}[r.IntN(8)]
		}
		return bytes(r.IntN(30))
	}
	for range n { // PBKDF2 itself, with few rounds
		p, salt, rounds := password(), bytes(r.IntN(150)), 1+r.IntN(400)
		key, err := pbkdf2.Key(sha256.New, p, []byte(salt), rounds, 32)
		if err != nil {
			panic(err)
		}
		fmt.Fprintf(w, "K %x %x %d %x\n", p, salt, rounds, key)
	}
	check := func(p, h string) {
		y := 0
		if check_password_(p, h) {
			y = 1
		}
		fmt.Fprintf(w, "C %x %x %d\n", p, h, y)
	}
	for i := range max(20, n/400) { // whole hashes, some with other rounds, some changed
		p, salt, rounds := password(), bytes(16), 100000+r.IntN(40000)
		if i%10 == 0 {
			rounds = []int{100000, 120000, 600000, 1000000, 99999}[i/10%5]
		}
		if i%4 == 0 {
			salt = bytes(16 + r.IntN(90))
		}
		key, _ := pbkdf2.Key(sha256.New, p, []byte(salt), rounds, 32)
		h := fmt.Sprintf("pbkdf2-sha256$%d$%x$%x", rounds, salt, key)
		if i%5 == 0 {
			h = hash_password_(p)
		}
		check(p, h)
		f := strings.Split(h, "$")
		alter := func(i int, s string) string {
			g := append([]string{}, f...)
			g[i] = s
			return strings.Join(g, "$")
		}
		check(p+"x", h)
		check(p, alter(3, f[3][:63]+string("0123456789abcdef"[r.IntN(16)]))) // the last digit, right in one of 16
		at := r.IntN(len(h))
		check(p, h[:at]+string(rune(33+r.IntN(90)))+h[at+1:]) // any one byte
		for _, v := range []string{strings.ToUpper(h), alter(2, strings.ToUpper(f[2])), alter(3, strings.ToUpper(f[3])), alter(1, "+"+f[1]), alter(1, "000"+f[1]),
			alter(1, "-"+f[1]), alter(1, f[1]+" "), alter(1, "++"+f[1]), alter(1, f[1][:1]+"_"+f[1][1:])} {
			if i < 40 {
				check(p, v)
			}
		}
		if i < 5 {
			for _, v := range []string{"", "$", "$$$", "$$$$", h + "$", "$" + h, h + "0", h + "00", h[:len(h)-1], h[:len(h)-2], h + "\n", h + "\x00", alter(0, "pbkdf2-sha512"),
				alter(0, "pbkdf2-sha25"), alter(0, "pbkdf2-sha2566"), alter(0, ""), alter(1, ""), alter(1, "+"), alter(1, "-"), alter(1, "0"), alter(1, "99999"), alter(1, "10000001"),
				alter(1, "9223372036854775808"), alter(1, "18446744073709651616"), alter(1, "184467440737096116160000000000000000000100000"), alter(1, "1e5"), alter(1, "0x186a0"),
				alter(1, "100000.0"), alter(1, "１00000"), alter(2, ""), alter(2, f[2][:30]), alter(2, f[2][:31]), alter(2, f[2]+"0"), alter(2, f[2][:31]+"g"), alter(2, f[2][:31]+"`"),
				alter(2, f[2][:31]+"/"), alter(2, f[2][:31]+":"), alter(2, f[2][:31]+"@"), alter(2, f[2][:31]+"G"), alter(2, f[2][:31]+"\x10"), alter(3, ""), alter(3, f[3]+f[3]), alter(3, f[3][:62]), alter(3, f[3][:63]+"z"),
				alter(3, f[3][:63]+"\x11"), f[0] + "$" + f[1] + "$" + f[2], strings.ReplaceAll(h, "$", "$$")} {
				check(p, v)
			}
		}
	}
	for _, v := range [][2]int{{100000, 15}, {100000, 0}, {100000, 16}, {99999, 16}, {10000000, 16}, {10000001, 16}} { // the limits, with the right key
		salt := bytes(v[1])
		key, _ := pbkdf2.Key(sha256.New, "limits", []byte(salt), v[0], 32)
		check("limits", fmt.Sprintf("pbkdf2-sha256$%d$%x$%x", v[0], salt, key))
	}
}

func verify() {
	in := bufio.NewReaderSize(os.Stdin, 1<<20)
	n, bad := 0, 0
	salts := map[string]bool{}
	for {
		line, err := in.ReadString('\n')
		if err != nil {
			break
		}
		f := strings.Split(strings.TrimSuffix(line, "\n"), " ")
		p, err := hex.DecodeString(f[1])
		parts := strings.Split(f[2], "$")
		if f[0] != "M" || err != nil || !check_password_(string(p), f[2]) || check_password_(string(p)+"x", f[2]) || parts[1] != "600000" || len(parts[2]) != 32 || salts[parts[2]] {
			bad++
			fmt.Println("REFUSED BY GO:", line)
		}
		salts[parts[2]] = true
		n++
	}
	fmt.Printf("%d hashes of password.c, %d refused by Go\n", n, bad)
	if bad > 0 || n == 0 {
		os.Exit(1)
	}
}
