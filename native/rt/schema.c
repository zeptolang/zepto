// Changing stored data to fit a program with other tables (planSchema, runMigrates and keepOld of runtime/schema.go).
#include "journal.h"
#include "sys.h"

void rt_err_str(Str *s);
void flushOut(void);

i64 schema_change(SchemaChange *c) {
    (void)c;
    flushOut();
    rt_err_str(S("native: changing stored tables is not supported yet\n"));
    sys_exit(4);
}
