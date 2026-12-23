/* The layout of native/rt/rt_amd64.elf, as load_rt (compiler/native/link.zepto) expects it: [0, text_end) to read and run, at
   the same place in the file, its first 1 KB left free for the headers of the program; then [data, data_end) to
   read and write. 64 KB lie between the two, so that they share no page of any size. */
PHDRS
{
    text PT_LOAD FILEHDR PHDRS FLAGS(5);
    data PT_LOAD FLAGS(6);
    stack PT_GNU_STACK FLAGS(6);
}
SECTIONS
{
    . = 0x400;
    .text : { *(.text .text.*) } :text
    .rodata : { *(.rodata .rodata.*) } :text
    .dynsym : { *(.dynsym) } :text           /* nobody reads these, the linker insists on them */
    .dynstr : { *(.dynstr) } :text
    .hash : { *(.hash) } :text
    .gnu.hash : { *(.gnu.hash) } :text
    .dynamic : { *(.dynamic) } :text
    .rela.dyn : { __rela_start = .; *(.rela.dyn) __rela_end = .; } :text
    . = ALIGN(64) + 0x10000;
    .data : { *(.data.rel.ro .data.rel.ro.*) *(.got) *(.got.plt) *(.data .data.*) } :data
    .bss : { *(.bss .bss.*) *(COMMON) } :data
    ASSERT(__rela_start == __rela_end, "the runtime needs relocations: remove static tables of pointers")
    /DISCARD/ : { *(.eh_frame) *(.eh_frame_hdr) *(.comment) *(.note.*) *(.gcc_except_table*) *(.interp) }
}
