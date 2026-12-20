package main

import (
	"go/types"
	"strings"
)

type Kind int

const (
	kErr   Kind = iota
	kVar        // not known yet; ref is set once it is
	kNever      // the type of fail(...)
	kVoid
	kInt
	kBig
	kFloat
	kBool
	kStr
	kList
	kMap
	kSet
	kTuple
	kOpt
	kFn // Args are the parameters, Ret the result
	kStruct
	kEnum
	kGo // a type of a Go package
	kHtml
	kPartial
)

type Type struct {
	K      Kind
	Args   []*Type
	Ret    *Type
	Struct *StructDecl
	Enum   *EnumDecl
	Go     types.Type
	ref    *Type
}

var (
	tyErr   = &Type{K: kErr}
	tyNever = &Type{K: kNever}
	tyVoid  = &Type{K: kVoid}
	tyInt   = &Type{K: kInt}
	tyBig   = &Type{K: kBig}
	tyFloat = &Type{K: kFloat}
	tyBool  = &Type{K: kBool}
	tyStr   = &Type{K: kStr}
	tyHtml  = &Type{K: kHtml}
)

func newVar() *Type                  { return &Type{K: kVar} }
func listOf(t *Type) *Type           { return &Type{K: kList, Args: []*Type{t}} }
func setOf(t *Type) *Type            { return &Type{K: kSet, Args: []*Type{t}} }
func mapOf(k, v *Type) *Type         { return &Type{K: kMap, Args: []*Type{k, v}} }
func optOf(t *Type) *Type            { return &Type{K: kOpt, Args: []*Type{t}} }
func tupleOf(ts ...*Type) *Type      { return &Type{K: kTuple, Args: ts} }
func fnOf(r *Type, a ...*Type) *Type { return &Type{K: kFn, Args: a, Ret: r} }

func prune(t *Type) *Type {
	for t != nil && t.K == kVar && t.ref != nil {
		t = t.ref
	}
	return t
}

func (t *Type) elem() *Type { return prune(t.Args[0]) }

func (t *Type) String() string {
	t = prune(t)
	if t == nil {
		return "nothing"
	}
	list := func(ts []*Type) string {
		var s []string
		for _, a := range ts {
			s = append(s, a.String())
		}
		return strings.Join(s, ", ")
	}
	switch t.K {
	case kVar:
		return "?"
	case kNever, kVoid:
		return "nothing"
	case kInt:
		return "int"
	case kBig:
		return "big"
	case kFloat:
		return "float"
	case kBool:
		return "bool"
	case kStr:
		return "str"
	case kList:
		return "[" + t.Args[0].String() + "]"
	case kSet:
		return "{" + t.Args[0].String() + "}"
	case kMap:
		return "{" + t.Args[0].String() + ": " + t.Args[1].String() + "}"
	case kTuple:
		return "(" + list(t.Args) + ")"
	case kOpt:
		if prune(t.Args[0]).K == kVar { // the type of a plain `none`
			return "none"
		}
		return t.Args[0].String() + "?"
	case kFn:
		s := "fn(" + list(t.Args) + ")"
		if r := prune(t.Ret); r.K != kVoid {
			s += " -> " + r.String()
		}
		return s
	case kStruct:
		return t.Struct.Name
	case kEnum:
		return t.Enum.Name
	case kHtml:
		return "Html"
	case kPartial:
		return "partial " + t.Args[0].String()
	case kGo:
		return goName(t.Go)
	}
	return "<error>"
}

func occurs(v, t *Type) bool {
	t = prune(t)
	if t == v {
		return true
	}
	for _, a := range t.Args {
		if occurs(v, a) {
			return true
		}
	}
	return t.Ret != nil && occurs(v, t.Ret)
}

// unify makes two types equal by filling in unknown ones, or reports that it can't.
func unify(a, b *Type) bool {
	a, b = prune(a), prune(b)
	if a == b || a.K == kErr || b.K == kErr {
		return true
	}
	if a.K == kVar {
		if occurs(a, b) {
			return false
		}
		a.ref = b
		return true
	}
	if b.K == kVar {
		return unify(b, a)
	}
	if a.K == kGo && b.K == kGo {
		return types.Identical(a.Go, b.Go)
	}
	if a.K != b.K || len(a.Args) != len(b.Args) || a.Struct != b.Struct || a.Enum != b.Enum {
		return false
	}
	for i := range a.Args {
		if !unify(a.Args[i], b.Args[i]) {
			return false
		}
	}
	return a.Ret == nil || unify(a.Ret, b.Ret)
}

func (t *Type) numeric() bool { return t.K == kInt || t.K == kBig || t.K == kFloat }

// hashable types can be map keys and set elements.
func hashable(t *Type) bool {
	t = prune(t)
	switch t.K {
	case kInt, kFloat, kBool, kStr, kVar, kErr:
		return true
	case kEnum:
		for _, v := range t.Enum.Variants {
			if len(v.Fields) > 0 {
				return false
			}
		}
		return true
	case kTuple:
		for _, a := range t.Args {
			if !hashable(a) {
				return false
			}
		}
		return true
	}
	return false
}

func ordered(t *Type) bool {
	t = prune(t)
	switch t.K {
	case kInt, kBig, kFloat, kBool, kStr, kVar, kErr:
		return true
	case kList, kTuple:
		for _, a := range t.Args {
			if !ordered(a) {
				return false
			}
		}
		return true
	}
	return false
}

func comparable_(t *Type) bool {
	t = prune(t)
	if t.K == kFn || t.K == kVoid || t.K == kGo && !types.Comparable(t.Go) {
		return false
	}
	for _, a := range t.Args {
		if !comparable_(a) {
			return false
		}
	}
	return true
}

func mutableRef(t *Type) bool {
	switch prune(t).K {
	case kList, kMap, kSet, kStruct:
		return true
	}
	return false
}
