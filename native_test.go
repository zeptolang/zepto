package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/zeptolang/zepto/native"
)

func TestNativeDeepRules(t *testing.T) {
	src := `
type Rate = float(0.0..1.0)
type Tag = str(1..5)

struct Plain {
    x: int
    y: str
}

struct PlainLoop {
    next: PlainLoop?
}

struct Addr {
    street: str
    floor: int(0..50)
}

struct Room {
    name: str(1..)
    size: int(1..)
    tags: [Tag](1..2) = ["ok"]
}

struct Metric {
    label: str("ok" | "warn")
    rate: Rate
    day: str(date)
    bigv: big(10..100)
}

struct Wrapper {
    plain: Plain
    addr: Addr
    metric: Metric
}

struct FloorPlan {
    rooms: [Room](1..2)
}

struct Node {
    val: int(0..10)
    next: Node?
}

enum Place {
    Empty
    PlainOnly(Plain)
    One(Addr)
    Named(r: Room, a: Addr)
}

enum Tree {
    Branch(Tree, Tree)
    Leaf(Addr)
}

let skip_plain = Plain(x=1, y="a")
let skip_plain_list = [Plain(x=1, y="a")]
let skip_plain_loop = PlainLoop(next=none)

let c01_addr_ok = Addr(street="x", floor=3)
let c02_addr_hi = Addr(street="x", floor=99)
let c03_addr_lo = Addr(street="x", floor=-1)

let c04_room_ok = Room(name="k", size=4, tags=["a", "bb"])
let c05_room_name = Room(name="", size=4, tags=["a"])
let c06_room_size = Room(name="k", size=0, tags=["a"])
let c07_room_tag_elem = Room(name="k", size=4, tags=["ok", ""])
let c08_room_tag_len = Room(name="k", size=4, tags=[])

let c09_metric_ok = Metric(label="ok", rate=0.5, day="2026-05-01", bigv=big(50))
let c10_metric_oneof = Metric(label="bad", rate=0.5, day="2026-05-01", bigv=big(50))
let c11_metric_rate = Metric(label="warn", rate=1.5, day="2026-05-01", bigv=big(50))
let c12_metric_date = Metric(label="ok", rate=0.5, day="not-a-date", bigv=big(50))
let c13_metric_big = Metric(label="ok", rate=0.5, day="2026-05-01", bigv=big(101))

let c14_wrap_ok = Wrapper(plain=Plain(x=1, y=""), addr=Addr(street="a", floor=0), metric=Metric(label="ok", rate=0.0, day="2026-05-01", bigv=big(10)))
let c15_wrap_addr = Wrapper(plain=Plain(x=1, y=""), addr=Addr(street="a", floor=51), metric=Metric(label="ok", rate=0.0, day="2026-05-01", bigv=big(10)))
let c16_wrap_metric = Wrapper(plain=Plain(x=1, y=""), addr=Addr(street="a", floor=5), metric=Metric(label="ok", rate=-0.5, day="2026-05-01", bigv=big(10)))

let c17_plan_ok = FloorPlan(rooms=[Room(name="k", size=1)])
let c18_plan_len = FloorPlan(rooms=[])
let c19_plan_deep = FloorPlan(rooms=[Room(name="k", size=1), Room(name="", size=2)])

let c20_list_empty: [Room] = []
let c21_list_ok = [Room(name="a", size=1), Room(name="b", size=2)]
let c22_list_bad = [Room(name="a", size=1), Room(name="b", size=0)]

let c23_opt_none: Addr? = none
let c24_opt_ok: Addr? = Addr(street="a", floor=10)
let c25_opt_bad: Addr? = Addr(street="a", floor=-2)

let c26_list_opt_none: [Addr?] = [none, none]
let c27_list_opt_ok: [Addr?] = [none, Addr(street="a", floor=5)]
let c28_list_opt_bad: [Addr?] = [none, Addr(street="a", floor=60)]

let c29_tup_ok = (1, Addr(street="a", floor=2), Room(name="k", size=1))
let c30_tup_first = (1, Addr(street="a", floor=70), Room(name="", size=0))
let c31_tup_second = (1, Addr(street="a", floor=2), Room(name="", size=0))

let c32_map_str_ok = {"a": Addr(street="x", floor=1), "b": Addr(street="y", floor=2)}
let c33_map_str_bad = {"ok": Addr(street="x", floor=1), "home": Addr(street="y", floor=99), "later": Addr(street="z", floor=-1)}
let c34_map_int_ok = {1: Room(name="a", size=1), 2: Room(name="b", size=2)}
let c35_map_int_bad = {10: Room(name="a", size=1), 20: Room(name="b", size=0)}

let c36_enum_empty: Place = Empty
let c37_enum_plain: Place = PlainOnly(Plain(x=1, y="a"))
let c38_enum_one_ok: Place = One(Addr(street="a", floor=5))
let c39_enum_one_bad: Place = One(Addr(street="a", floor=55))
let c40_enum_named_0: Place = Named(Room(name="", size=1), Addr(street="a", floor=99))
let c41_enum_named_1: Place = Named(Room(name="k", size=1), Addr(street="a", floor=-3))

let c42_rec_struct_ok = Node(val=1, next=Node(val=2, next=none))
let c43_rec_struct_bad = Node(val=1, next=Node(val=2, next=Node(val=11, next=none)))

let c44_rec_enum_ok: Tree = Branch(Leaf(Addr(street="a", floor=1)), Leaf(Addr(street="b", floor=2)))
let c45_rec_enum_bad: Tree = Branch(Leaf(Addr(street="a", floor=1)), Branch(Leaf(Addr(street="b", floor=2)), Leaf(Addr(street="c", floor=88))))

let c46_combo_1: {str: [(Place, Addr?)]} = {"k": [(Empty, none), (One(Addr(street="x", floor=99)), none)]}
let c47_combo_2: {str: [(Place, Addr?)]} = {"k": [(Empty, none), (Empty, Addr(street="x", floor=-4))]}

fn main() {}
`
	want := []struct {
		name string
		msg  string
	}{
		{"c01_addr_ok", "OK"},
		{"c02_addr_hi", ".floor must be from 0 to 50"},
		{"c03_addr_lo", ".floor must be from 0 to 50"},
		{"c04_room_ok", "OK"},
		{"c05_room_name", ".name must have at least 1 character"},
		{"c06_room_size", ".size must be at least 1"},
		{"c07_room_tag_elem", ".tags [1] must have 1 to 5 characters"},
		{"c08_room_tag_len", ".tags must have 1 to 2 elements"},
		{"c09_metric_ok", "OK"},
		{"c10_metric_oneof", ".label must be one of: ok, warn"},
		{"c11_metric_rate", ".rate must be from 0 to 1"},
		{"c12_metric_date", ".day must be a date like 2026-05-01"},
		{"c13_metric_big", ".bigv is out of range"},
		{"c14_wrap_ok", "OK"},
		{"c15_wrap_addr", ".addr.floor must be from 0 to 50"},
		{"c16_wrap_metric", ".metric.rate must be from 0 to 1"},
		{"c17_plan_ok", "OK"},
		{"c18_plan_len", ".rooms must have 1 to 2 elements"},
		{"c19_plan_deep", ".rooms[1].name must have at least 1 character"},
		{"c20_list_empty", "OK"},
		{"c21_list_ok", "OK"},
		{"c22_list_bad", "[1].size must be at least 1"},
		{"c23_opt_none", "OK"},
		{"c24_opt_ok", "OK"},
		{"c25_opt_bad", ".floor must be from 0 to 50"},
		{"c26_list_opt_none", "OK"},
		{"c27_list_opt_ok", "OK"},
		{"c28_list_opt_bad", "[1].floor must be from 0 to 50"},
		{"c29_tup_ok", "OK"},
		{"c30_tup_first", "[1].floor must be from 0 to 50"},
		{"c31_tup_second", "[2].name must have at least 1 character"},
		{"c32_map_str_ok", "OK"},
		{"c33_map_str_bad", "[home].floor must be from 0 to 50"},
		{"c34_map_int_ok", "OK"},
		{"c35_map_int_bad", "[20].size must be at least 1"},
		{"c36_enum_empty", "OK"},
		{"c37_enum_plain", "OK"},
		{"c38_enum_one_ok", "OK"},
		{"c39_enum_one_bad", "(One).0.floor must be from 0 to 50"},
		{"c40_enum_named_0", "(Named).0.name must have at least 1 character"},
		{"c41_enum_named_1", "(Named).1.floor must be from 0 to 50"},
		{"c42_rec_struct_ok", "OK"},
		{"c43_rec_struct_bad", ".next.next.val must be from 0 to 10"},
		{"c44_rec_enum_ok", "OK"},
		{"c45_rec_enum_bad", "(Branch).1(Branch).1(Leaf).0.floor must be from 0 to 50"},
		{"c46_combo_1", "[k][1][0](One).0.floor must be from 0 to 50"},
		{"c47_combo_2", "[k][1][1].floor must be from 0 to 50"},
	}

	files := []*Source{{Name: "deep_rules.zepto", Text: src}}
	prog, d := nativeCheck(files, false, nil, map[string]bool{})
	if len(d.list) > 0 {
		t.Fatalf("check errors:\n%s", d.Render(files))
	}
	optimize(prog)

	// Verify table structs are skipped by deepRules, matching web.go.
	tableSrc := "table T { n: int(1..9) }\nfn main() {}\n"
	tprog, td := nativeCheck([]*Source{{Name: "tbl.zepto", Text: tableSrc}}, false, nil, map[string]bool{})
	if len(td.list) > 0 {
		t.Fatalf("table check errors:\n%s", td.Render([]*Source{{Name: "tbl.zepto", Text: tableSrc}}))
	}
	tg := &ngen{prog: tprog, m: &native.Module{Main: "f_main", Init: "init_globals"}, globals: map[*Sym]int64{}, has: map[*Sym]int64{}, fnames: map[*FnDecl]string{}, strs: map[string]string{}, variants: map[string]*Variant{}, deep: map[string]string{}}
	tg.tg = &gen{prog: tprog, tuples: map[int]bool{}, helper: map[string]bool{}, imported: map[string]string{}}
	if got := tg.deepRules(tprog.Structs[0].t); got != "" {
		t.Fatalf("deepRules on table struct = %q, want \"\"", got)
	}

	for _, opt := range []bool{true, false} {
		g := &ngen{prog: prog, m: &native.Module{Main: "f_main", Init: "init_globals"}, globals: map[*Sym]int64{}, has: map[*Sym]int64{}, fnames: map[*FnDecl]string{}, strs: map[string]string{}, variants: map[string]*Variant{}, deep: map[string]string{}}
		g.tg = &gen{prog: prog, tuples: map[int]bool{}, helper: map[string]bool{}, imported: map[string]string{}}
		for _, e := range prog.Enums {
			for _, v := range e.Variants {
				if len(v.Fields) == 0 {
					g.variants[variantGo(v)] = v
				}
			}
		}
		for _, l := range prog.Lets {
			g.globals[l.Pat.sym] = int64(g.m.BSS)
			g.m.BSS += 8
		}
		for _, f := range prog.Files {
			g.m.Files = append(g.m.Files, f.Name)
		}
		g.captured = map[*Sym]bool{}
		g.start("init_globals", nil, tyVoid)
		for _, l := range prog.Lets {
			g.assignPat(l.Pat, g.expr(l.X), true)
		}
		g.finish()

		g.captured = map[*Sym]bool{}
		g.start("f_main", nil, tyVoid)
		seen := 0
		for _, l := range prog.Lets {
			name := l.Pat.Name
			lt := prune(l.Pat.sym.t)
			// Verify native deepRules agrees with Go gen.deepRules on whether a function is needed.
			goNeed := g.tg.deepRules(lt) != ""
			natFn := g.deepRules(lt)
			if strings.HasPrefix(name, "skip_") {
				if natFn != "" || goNeed {
					t.Fatalf("%s: deepRules = %q (goNeed=%v), want none", name, natFn, goNeed)
				}
				continue
			}
			if natFn == "" || !goNeed {
				t.Fatalf("%s: deepRules = %q (goNeed=%v), want function", name, natFn, goNeed)
			}
			// Deduplication check: calling deepRules again for the same type returns the same name.
			if again := g.deepRules(lt); again != natFn {
				t.Fatalf("%s: deepRules not deduplicated: %q vs %q", name, natFn, again)
			}
			ld := native.NewIns(native.OpLoadG)
			ld.Dst, ld.Sym, ld.Imm = g.reg(lt), "bss", g.globals[l.Pat.sym]
			g.emit(ld)
			m := g.call(natFn, tyInt, ld.Dst)
			bad, ok, done := g.f.NewBlock(), g.f.NewBlock(), g.f.NewBlock()
			g.br(m, bad, ok)
			g.enter(bad)
			g.rt("rt_out_str", nil, g.str(name+": "))
			g.rt("rt_out_str", nil, m)
			g.rt("rt_out_str", nil, g.str("\n"))
			g.jmp(done)
			g.enter(ok)
			g.rt("rt_out_str", nil, g.str(name+": OK\n"))
			g.jmp(done)
			g.enter(done)
			seen++
		}
		g.finish()
		for len(g.later) > 0 {
			f := g.later[0]
			g.later = g.later[1:]
			f()
		}
		if seen != len(want) {
			t.Fatalf("tested %d cases, want %d", seen, len(want))
		}

		native.Opt = opt
		bin, err := native.Build(g.m, nativeTarget())
		if err != nil {
			t.Fatalf("native.Build(opt=%v): %v", opt, err)
		}
		exe := filepath.Join(t.TempDir(), "deep_rules")
		if err := os.WriteFile(exe, bin, 0o755); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(exe).CombinedOutput()
		if err != nil {
			t.Fatalf("run(opt=%v): %v\n%s", opt, err, out)
		}
		lines := strings.Split(strings.TrimSuffix(string(out), "\n"), "\n")
		if len(lines) != len(want) {
			t.Fatalf("opt=%v: got %d lines, want %d:\n%s", opt, len(lines), len(want), out)
		}
		for i, w := range want {
			exp := w.name + ": " + w.msg
			if lines[i] != exp {
				t.Errorf("opt=%v case %s: got %q, want %q", opt, w.name, lines[i], exp)
			}
		}
	}
}
