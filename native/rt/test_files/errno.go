//go:build ignore

// Prints the texts of syscall.Errno as Go has them on the system it runs on, as a C table of
// native/rt/errno.h (arrays of characters, not pointers: the runtime has no relocations). An empty
// text means that Go writes "errno N". Made on Linux and on macOS (ARM64 both):
//
//	go run errno.go linux > l.h; GOOS=darwin go build -o e errno.go; ./e darwin > d.h   (on the Mac)
//	(head -3 ../errno.h; cat l.h d.h) > new.h && mv new.h ../errno.h
package main

import (
	"fmt"
	"os"
	"strconv"
	"syscall"
)

func main() {
	last := 0
	for i := 1; i < 256; i++ {
		if syscall.Errno(i).Error() != "errno "+strconv.Itoa(i) {
			last = i
		}
	}
	fmt.Printf("static const char errno_%s[%d][50] = {\n", os.Args[1], last+1)
	for i := 0; i <= last; i++ {
		s := syscall.Errno(i).Error()
		if s == "errno "+strconv.Itoa(i) {
			s = ""
		}
		fmt.Printf("    %q,\n", s)
	}
	fmt.Printf("};\n\n")
}
