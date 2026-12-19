// Time and CSV for compiled Zepto programs.
package main

import (
	"strings"
	"time"
)

func now_() int    { return int(time.Now().Unix()) }
func now_ms_() int { return int(time.Now().UnixMilli()) }

func iso_time_(s int) string { return time.Unix(int64(s), 0).UTC().Format("2006-01-02T15:04:05Z") }

// Dates are text like 2026-05-01, times like 2026-05-01T12:30, with optional seconds and Z. So they
// can be compared and sorted as they are.
func parseTime(s, format string) (time.Time, bool) {
	layout := "2006-01-02"
	if format == "datetime" {
		layout = "2006-01-02T15:04"
		if t := strings.TrimSuffix(s, "Z"); len(t) == 19 {
			layout += ":05"
		}
		s = strings.TrimSuffix(s, "Z")
	}
	t, err := time.Parse(layout, s)
	return t, err == nil && len(s) == len(layout) && t.Year() >= 1
}

func isTime(s, format string) bool { _, ok := parseTime(s, format); return ok }

func mustTime(s string) time.Time {
	for _, f := range []string{"date", "datetime"} {
		if t, ok := parseTime(s, f); ok {
			return t
		}
	}
	failStatus(400, "not a date or time: "+quote(s))
	return time.Time{}
}

func today_() string          { return time.Now().UTC().Format("2006-01-02") }
func unix_time_(s string) int { return int(mustTime(s).Unix()) }
func weekday_(s string) int   { return (int(mustTime(s).Weekday()) + 6) % 7 }
func days_between_(a, b string) int {
	return int(mustTime(b[:min(10, len(b))]).Sub(mustTime(a[:min(10, len(a))])).Hours() / 24)
}

// add_days_ keeps the time of day if there is one.
func add_days_(s string, n int) string {
	t := mustTime(s)
	if n > 4000000 || n < -4000000 {
		failStatus(400, "the date is out of range")
	}
	if t = t.AddDate(0, 0, n); t.Year() < 1 || t.Year() > 9999 {
		failStatus(400, "the date is out of range")
	}
	return t.Format("2006-01-02") + s[10:]
}

// csv_rows_ never fails: a quote that is not closed ends with the text.
func csv_rows_(s string) *List[*List[string]] {
	rows := &List[*List[string]]{}
	s = strings.TrimPrefix(s, "\uFEFF")
	for i := 0; i < len(s); {
		row := &List[string]{}
		for {
			var b strings.Builder
			if i < len(s) && s[i] == '"' {
				for i++; i < len(s); i++ {
					if s[i] == '"' {
						if i+1 < len(s) && s[i+1] == '"' {
							i++
						} else {
							i++
							break
						}
					}
					b.WriteByte(s[i])
				}
			}
			for i < len(s) && s[i] != ',' && s[i] != '\n' && s[i] != '\r' {
				b.WriteByte(s[i])
				i++
			}
			row.a = append(row.a, b.String())
			if i >= len(s) || s[i] != ',' {
				break
			}
			i++
		}
		if i < len(s) && s[i] == '\r' {
			i++
		}
		if i < len(s) && s[i] == '\n' {
			i++
		}
		rows.a = append(rows.a, row)
	}
	return rows
}

// csv_text_ puts ' before cells that a spreadsheet would take for a formula. Numbers stay.
func csv_text_(rows *List[*List[string]]) string {
	var b strings.Builder
	for _, r := range rows.a {
		for i, c := range r.a {
			if i > 0 {
				b.WriteByte(',')
			}
			if c != "" && strings.IndexByte("=+-@\t\r", c[0]) >= 0 {
				if _, ok := parseFloat(c); !ok {
					c = "'" + c
				}
			}
			if strings.ContainsAny(c, ",\"\r\n") {
				c = `"` + strings.ReplaceAll(c, `"`, `""`) + `"`
			}
			b.WriteString(c)
		}
		b.WriteString("\r\n")
	}
	return b.String()
}
