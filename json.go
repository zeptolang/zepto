package main

import (
	"fmt"
	"strconv"
	"strings"
)

// parse_json(text) reads JSON straight into the type that is expected, and to_json(value) writes
// any value. Both are generated per type, so a mistake in the data is reported with its place:
// "JSON: .items[2].price should be a number, but it is a string".

// Data of unknown shape uses this enum, which is added to programs that mention it.
const jsonEnum = `enum Json { JNull, JBool(value: bool), JInt(value: int), JFloat(value: float), JStr(value: str), JList(items: [Json]), JMap(items: {str: Json}) }`

// prelude adds the Json enum to a program that uses the name without declaring it.
func prelude(prog *Program) {
	if !prog.uses("Json", "parse_json") {
		return
	}
	for _, e := range prog.Enums {
		if e.Name == "Json" {
			return
		}
	}
	for _, s := range prog.Structs {
		if s.Name == "Json" {
			return
		}
	}
	extra, _ := parse(jsonEnum)
	extra.Enums[0].Builtin = true
	prog.Enums = append(prog.Enums, extra.Enums...)
}

// jsonable reports what keeps a type out of JSON, or "".
func jsonable(t *Type, read bool, seen map[any]bool) string {
	t = prune(t)
	if seen == nil {
		seen = map[any]bool{}
	}
	switch t.K {
	case kInt, kFloat, kBig, kStr, kBool, kVar, kErr:
		return ""
	case kList, kOpt, kSet, kTuple:
		for _, a := range t.Args {
			if s := jsonable(a, read, seen); s != "" {
				return s
			}
		}
		return ""
	case kMap:
		if k := prune(t.Args[0]).K; k != kStr && k != kInt && k != kVar {
			return "maps in JSON need str or int keys, not " + t.Args[0].String()
		}
		return jsonable(t.Args[1], read, seen)
	case kStruct:
		if seen[t.Struct] {
			return ""
		}
		seen[t.Struct] = true
		for _, f := range t.Struct.Fields {
			if s := jsonable(f.t, read, seen); s != "" {
				return s
			}
		}
		return ""
	case kEnum:
		if seen[t.Enum] {
			return ""
		}
		seen[t.Enum] = true
		for _, v := range t.Enum.Variants {
			for _, f := range v.Fields {
				if s := jsonable(f.t, read, seen); s != "" {
					return s
				}
			}
		}
		return ""
	}
	return "a value of type " + t.String() + " has no JSON form"
}

// toJSON returns Go code of a func(T, *jsonWriter).
func (g *gen) toJSON(t *Type) string {
	t = prune(t)
	switch t.K {
	case kInt, kVar:
		return "jsonInt"
	case kBig:
		return "jsonBig"
	case kFloat:
		return "jsonFloat"
	case kBool:
		return "jsonBool"
	case kStr:
		return "jsonStr"
	case kList:
		return "jsonList(" + g.toJSON(t.Args[0]) + ")"
	case kSet:
		return "jsonSet(" + g.toJSON(t.Args[0]) + ")"
	case kOpt:
		return "jsonOpt(" + g.toJSON(t.Args[0]) + ")"
	case kMap:
		return "jsonMap[" + g.typ(t.Args[0]) + "](" + g.toJSON(t.Args[1]) + ")"
	case kTuple:
		s := "func(x " + g.typ(t) + ", w *jsonWriter) { w.open('[')\n"
		for i, a := range t.Args {
			s += fmt.Sprintf("w.item(); %s(x.F%d, w)\n", g.toJSON(a), i)
		}
		return s + "w.close(']') }"
	case kStruct:
		name := "jsonOf_" + t.Struct.Name
		g.once(name, func() {
			g.emit("func %s(x *S_%s, w *jsonWriter) { w.open('{')", name, t.Struct.Name)
			for _, f := range t.Struct.Fields {
				g.emit("w.key(%q); %s(x.F_%s, w)", f.Name, g.toJSON(f.t), f.Name)
			}
			g.emit("w.close('}') }")
		})
		return name
	}
	name := "jsonOf_" + t.Enum.Name
	g.once(name, func() {
		g.emit("func %s(x E_%s, w *jsonWriter) { switch x := x.(type) {", name, t.Enum.Name)
		for _, v := range t.Enum.Variants {
			g.emit("case *%s: _ = x", variantStruct(v))
			switch {
			case t.Enum.Builtin && len(v.Fields) == 0:
				g.emit("w.raw(\"null\")")
			case t.Enum.Builtin:
				g.emit("%s(x.F0, w)", g.toJSON(v.Fields[0].t))
			case len(v.Fields) == 0:
				g.emit("jsonStr(%q, w)", v.Name)
			default: // {"Circle": {"r": 2.0}}, or a list if the fields have no names
				named := v.Fields[0].Name != ""
				open, end := "[", "]"
				if named {
					open, end = "{", "}"
				}
				g.emit("w.open('{'); w.key(%q); w.open('%s')", v.Name, open)
				for i, f := range v.Fields {
					if named {
						g.emit("w.key(%q)", f.Name)
					} else {
						g.emit("w.item()")
					}
					g.emit("%s(x.F%d, w)", g.toJSON(f.t), i)
				}
				g.emit("w.close('%s'); w.close('}')", end)
			}
		}
		g.emit("} }")
	})
	return name
}

// fromJSON returns Go code of a func(*jsonNode) T.
func (g *gen) fromJSON(t *Type) string {
	t = prune(t)
	switch t.K {
	case kInt, kVar:
		return "jsonToInt"
	case kBig:
		return "jsonToBig"
	case kFloat:
		return "jsonToFloat"
	case kBool:
		return "jsonToBool"
	case kStr:
		return "jsonToStr"
	case kList:
		return "jsonToList(" + g.fromJSON(t.Args[0]) + ")"
	case kSet:
		return "jsonToSet(" + g.fromJSON(t.Args[0]) + ")"
	case kOpt:
		return "jsonToOpt(" + g.fromJSON(t.Args[0]) + ")"
	case kMap:
		return "jsonToMap(" + map[bool]string{true: "jsonKeyInt", false: "jsonKeyStr"}[prune(t.Args[0]).K == kInt] + ", " + g.fromJSON(t.Args[1]) + ")"
	case kTuple:
		s := "func(n *jsonNode) " + g.typ(t) + " { n.tuple(" + strconv.Itoa(len(t.Args)) + "); return " + g.typ(t) + "{"
		for i, a := range t.Args {
			s += fmt.Sprintf("%s(n.list[%d]), ", g.fromJSON(a), i)
		}
		return s + "} }"
	case kStruct:
		name := "jsonTo_" + t.Struct.Name
		g.once(name, func() {
			g.emit("func %s(n *jsonNode) *S_%s { n.want('{', \"an object\"); x := &S_%s{}", name, t.Struct.Name, t.Struct.Name)
			for _, f := range t.Struct.Fields {
				g.emit("if c := n.field(%q); c != nil { x.F_%s = %s(c)", f.Name, f.Name, g.fromJSON(f.t))
				if !t.Struct.Table {
					g.rules(f.TE, f.t, "x.F_"+f.Name, "c.broken")
				}
				g.emit("} else {")
				if f.Def != nil {
					def := g.expr(f.Def)
					if cl := g.clone(f.t); cl != "" { // every value has a list of its own, also when the default is a global
						def = cl + "(" + def + ")"
					}
					g.emit("x.F_%s = %s", f.Name, def)
				} else {
					g.emit("n.missing(%q)", f.Name)
				}
				g.emit("}")
			}
			g.emit("return x }")
		})
		return name
	}
	name := "jsonTo_" + t.Enum.Name
	g.once(name, func() {
		e := "E_" + t.Enum.Name
		g.emit("func %s(n *jsonNode) %s {", name, e)
		if t.Enum.Builtin {
			g.emit("switch n.kind {")
			for i, k := range []string{"'n'", "'b'", "'i'", "'f'", "'\"'", "'['", "'{'"} {
				v := t.Enum.Variants[i]
				if len(v.Fields) == 0 {
					g.emit("case %s: return %s", k, variantGo(v))
				} else {
					g.emit("case %s: return &%s{%s(n)}", k, variantStruct(v), g.fromJSON(v.Fields[0].t))
				}
			}
			g.emit("}; panic(\"unreachable\") }")
			return
		}
		var names []string
		g.emit("tag, c := n.variant(); _ = c; switch tag {")
		for _, v := range t.Enum.Variants {
			names = append(names, v.Name)
			g.emit("case %q:", v.Name)
			if len(v.Fields) == 0 {
				g.emit("return %s", variantGo(v))
				continue
			}
			g.emit("if c != nil {")
			named := v.Fields[0].Name != ""
			if named {
				g.emit("c.want('{', \"an object\")")
			} else {
				g.emit("c.tuple(%d)", len(v.Fields))
			}
			g.emit("x := &%s{}", variantStruct(v))
			for i, f := range v.Fields {
				if named {
					g.emit("if f := c.field(%q); f != nil { x.F%d = %s(f) } else { c.missing(%q) }", f.Name, i, g.fromJSON(f.t), f.Name)
				} else {
					g.emit("x.F%d = %s(c.list[%d])", i, g.fromJSON(f.t), i)
				}
			}
			g.emit("return x }")
		}
		g.emit("}; n.bad(%q); return nil }", "one of "+strings.Join(names, ", "))
	})
	return name
}

// once writes a helper function at the end of the program the first time it is needed.
func (g *gen) once(name string, write func()) {
	if !g.helper[name] {
		g.helper[name] = true
		g.queue = append(g.queue, write)
	}
}
