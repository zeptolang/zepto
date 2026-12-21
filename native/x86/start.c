// What a program written by the C trial (native/cgen.go on the branch release) needs besides the runtime, for the tests.
#ifdef __APPLE__
// get_etext and get_end of macOS do not add the slide of the program, so the collector would read another place.
// The programs are compiled with -Dget_etext=x86_data_start -Dget_end=x86_data_end.
extern char from[] __asm__("segment$start$__DATA"), to[] __asm__("segment$end$__DATA");
unsigned long x86_data_start(void) { return (unsigned long)from; }
unsigned long x86_data_end(void) { return (unsigned long)to; }
#else
// Linux without a libc: the first object of the link, so that __data_start is the start of .data.
__attribute__((section(".data"), aligned(16))) char __data_start[16] = {1};
int main(int argc, char **argv, char **envp);
__attribute__((used)) void start_c(long *sp) {
    main((int)sp[0], (char **)(sp + 1), (char **)(sp + 2 + sp[0]));
    for (;;) {}
}
#ifdef __x86_64__
__asm__(".text\n.globl _start\n_start:\n  xorl %ebp, %ebp\n  movq %rsp, %rdi\n  andq $-16, %rsp\n  callq start_c\n");
#else
__asm__(".text\n.globl _start\n_start:\n  mov x29, #0\n  mov x30, #0\n  mov x0, sp\n  bl start_c\n");
#endif
#endif
