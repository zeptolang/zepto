// What a compiled Zepto program says about its stored data: the tables with their columns and types,
// and what the author wrote about data that is already there (`was`, `drop`, `migrate`). Generated
// code fills `declared` in before main runs. This file does not depend on how rows are kept.
package main

// schemaCol is a column of a table, or a field of the struct that a migrate reads stored rows as.
type schemaCol struct {
	name, typ, was string // typ as the data file records it; was: the name in stored data, or ""
	def, unique    bool   // def: it has a default, so a stored row without it can be filled
	line           int
}

type schemaTable struct {
	name, was, at string // at: file:line of the declaration
	cols          []schemaCol
}

// schemaDrop is stored data that the author allows to delete: a table (col is "") or a column.
type schemaDrop struct{ table, col, at string }

// schemaMigrate is code that runs once for every stored row of a table.
type schemaMigrate struct {
	table, old, hash, at string      // old: the struct that the stored row is read as, or ""
	sets                 []string    // the columns that the code assigns
	oldCols              []schemaCol // the fields of that struct
	run                  func(row any, old *jsonNode)
}

// declared.types holds the structs and enums that columns use, by name: "struct{city: str, zip: str =}"
// (the = marks a field with a default) or "enum{Dot, Circle(r: float), Pair(int, int)}".
var declared = struct {
	tables   []*schemaTable
	types    map[string]string
	drops    []schemaDrop
	migrates []*schemaMigrate
}{types: map[string]string{}}
