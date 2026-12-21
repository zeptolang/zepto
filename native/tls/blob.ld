/* The layout of the blob: one image that may be loaded at any address that is a multiple of 4 KB, in
   two parts that keep their distance: [0, text_end) to read and run, [data, data_end) to read and write,
   zero from file_end on. tls.c finds everything through the head at offset 0 (struct TlsImage in
   native/rt/tls.h); the linker of the compiler needs only its program headers. */
PHDRS
{
    text PT_LOAD FLAGS(5);
    data PT_LOAD FLAGS(6);
    stack PT_GNU_STACK FLAGS(6);
}
SECTIONS
{
    . = 0;
    .head : {
        QUAD(0x31304253544c545a)             /* "ZTLTSB01", read as a little-endian number */
        LONG(__relr_start) LONG(__relr_end)  /* the words that need the address of the image, packed (RELR) */
        LONG(__data) LONG(__const_end) LONG(__file_end) LONG(__data_end)
        LONG(ztls_init) LONG(ztls_version)
        LONG(ztls_roots_new) LONG(ztls_roots_add) LONG(ztls_config_new) LONG(ztls_config_free)
        LONG(ztls_new) LONG(ztls_free) LONG(ztls_space) LONG(ztls_fed) LONG(ztls_out) LONG(ztls_sent)
        LONG(ztls_read) LONG(ztls_write) LONG(ztls_close) LONG(ztls_error)
    } :text
    .text : { *(.text .text.*) } :text
    .rodata : { *(.rodata .rodata.*) } :text
    .relr.dyn : { __relr_start = .; *(.relr.dyn) __relr_end = .; } :text
    .rela.dyn : { __rela_start = .; *(.rela.dyn) __rela_end = .; } :text
    .dynsym : { *(.dynsym) } :text           /* nobody reads these five, the linker insists on them */
    .dynstr : { *(.dynstr) } :text
    .hash : { *(.hash) } :text
    .gnu.hash : { *(.gnu.hash) } :text
    .dynamic : { *(.dynamic) } :text
    __text_end = .;
    /* The next 64 KB page, at the same place in it: no byte of the file is wasted, and even with pages
       of 64 KB no page belongs to both parts. */
    . = ALIGN(16) + 0x10000;
    __data = .;
    .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) *(.got) *(.got.plt) } :data
    . = ALIGN(8);
    __const_end = .;                         /* [data, const_end) is never written after the relocations */
    .data : { *(.data .data.*) } :data
    __file_end = .;
    .bss : { *(.bss .bss.*) *(COMMON) } :data
    . = ALIGN(16);
    __data_end = .;
    ASSERT(__rela_start == __rela_end, "a relocation that RELR cannot hold")
    /DISCARD/ : { *(.eh_frame) *(.eh_frame_hdr) *(.comment) *(.note.*) *(.ARM.*) *(.gcc_except_table*) *(.interp) }
}
