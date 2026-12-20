// lltable DSYM OUT writes the table of places of a release build, see native/lllines.go.
package main

import (
	"fmt"
	"os"

	"github.com/zeptolang/zepto/native"
)

func main() {
	b, err := native.LineTable(os.Args[1])
	if err == nil {
		err = os.WriteFile(os.Args[2], b, 0o644)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "lltable:", err)
		os.Exit(1)
	}
}
