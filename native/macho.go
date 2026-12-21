package native

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"slices"
)

// The executable for macOS on ARM64. The kernel and dyld load it like a program linked by ld64, so it
// carries the load commands they check, and an ad-hoc code signature, without which arm64 macOS does
// not start a program. Nothing is imported; libSystem is named because dyld expects every program to
// link it.
//
// Memory, above the 4 GB of __PAGEZERO: __TEXT holds the header, the code and the read-only part of
// the runtime image; __RTDATA the writable part of the image; __DATA the data and globals of the
// program; __LINKEDIT the fixups and the signature. The code comes before the runtime because the
// runtime reaches its writable part PC-relative, so the two parts keep the distance they have in the
// image, and the gap between them (64 KB) is too small for the code of most programs. The runtime's writable part is a
// segment of its own so that its zeroed memory (64 KB of output buffer) takes no room in the file.
//
// The system loads the program at a random address. Code and runtime address everything PC-relative;
// the absolute addresses in the data are rebased by dyld, through chained fixups.

const (
	machoBase = 0x100000000 // the address the file is linked at, above __PAGEZERO
	machoPage = 0x4000
	machoHead = 0x400 // room for the header and the load commands; the code follows
	// The identifier in the signature. ld64 takes the file name, which Build does not know.
	machoID = "zepto-program"
)

func buildMachO(p *program, rt *rtImage) ([]byte, error) {
	m := p.m
	textSize := uint64(len(p.text)) * 4
	// The runtime's adrp instructions need it at the same offset in a 4 KB page as in its image.
	// If ld placed rt.data on a 64 KB boundary right after rt.textEnd, align rtAt to a 16 KB page
	// so __TEXT and __RTDATA do not share a macOS page.
	rtAt := alignUp(machoHead+textSize, 0x1000)
	textEnd := alignUp(rtAt+rt.textEnd, machoPage)
	rtData := (rtAt + rt.data) &^ (machoPage - 1)
	if rtData < textEnd {
		rtAt = alignUp(machoHead+textSize, machoPage)
		textEnd = alignUp(rtAt+rt.textEnd, machoPage)
		rtData = (rtAt + rt.data) &^ (machoPage - 1)
	}
	if rtData < textEnd {
		return nil, fmt.Errorf("native: the parts of the runtime image are too close for 16 KB pages")
	}
	data := alignUp(rtAt+rt.dataEnd, machoPage)
	bss := alignUp(data+uint64(len(m.Data)), 16)
	bssEnd := bss + alignUp(uint64(m.BSS), 16)
	dataEnd := max(alignUp(bssEnd, machoPage), data+machoPage) // __DATA is never empty
	// The TLS blob follows in two segments of its own, with its parts at their distance.
	linkedit := dataEnd
	var tls *tlsImage
	var tlsText, tlsData uint64 // addresses; tlsText is also where offset 0 of the blob is
	if m.TLS {
		var err error
		if tls, err = loadTLS(); err != nil {
			return nil, err
		}
		tlsText = dataEnd
		tlsData = (tlsText + tls.dataAt) &^ (machoPage - 1)
		if tlsData < alignUp(tlsText+uint64(len(tls.text)), machoPage) {
			return nil, fmt.Errorf("native: the parts of the TLS blob are too close for 16 KB pages")
		}
		linkedit = alignUp(tlsText+tls.memEnd, machoPage)
	}
	d, err := p.link(rt, layout{machoBase + rtAt, machoBase + machoHead, machoBase + data, machoBase + bss, machoBase + bssEnd, machoBase + tlsText})
	if err != nil {
		return nil, err
	}

	// Every address in the data becomes a DYLD_CHAINED_PTR_64 rebase: the address before the slide in
	// the low 36 bits, and in bits 51-62 the distance to the next one in the same page, in 4-byte steps.
	starts := make([]uint16, (dataEnd-data)/machoPage)
	for i := range starts {
		starts[i] = 0xffff // DYLD_CHAINED_PTR_START_NONE
	}
	offs := make([]int, len(m.DataRel))
	for i, r := range m.DataRel {
		offs[i] = r.Off
	}
	var imports []string
	if m.TLS { // the two words after the address of the blob are bound by dyld: bit 63, and the number of the import
		imports = []string{"_dlopen", "_dlsym"}
		for i := range imports {
			off := m.DataSym["$tls"] + 8 + 8*i
			offs = append(offs, off)
			binary.LittleEndian.PutUint64(d[off:], 1<<63|uint64(i))
		}
	}
	slices.Sort(offs)
	for i, off := range offs {
		if off%4 != 0 || i > 0 && off == offs[i-1] {
			return nil, fmt.Errorf("native: misaligned address in the data")
		}
		if i == 0 || offs[i-1]/machoPage != off/machoPage {
			starts[off/machoPage] = uint16(off % machoPage)
		}
		var next uint64
		if i+1 < len(offs) && offs[i+1]/machoPage == off/machoPage {
			next = uint64(offs[i+1]-off) / 4
		}
		binary.LittleEndian.PutUint64(d[off:], binary.LittleEndian.Uint64(d[off:])|next<<51)
	}

	// The file: segments start at page boundaries, and __LINKEDIT ends with the signature.
	rtFile := rtAt + rt.data - rtData + uint64(len(rt.file)) - rt.dataOff
	rtDataOff := textEnd
	dataOff := rtDataOff + alignUp(rtFile, machoPage)
	linkOff := dataOff + alignUp(uint64(len(d)), machoPage)
	nseg := 5
	tlsOff, tlsDataOff, tlsDataFile := linkOff, uint64(0), uint64(0)
	if tls != nil {
		nseg = 7
		tlsDataOff = tlsOff + alignUp(uint64(len(tls.text)), machoPage)
		tlsDataFile = tlsText + tls.dataAt - tlsData + uint64(len(tls.data))
		linkOff = tlsDataOff + alignUp(tlsDataFile, machoPage)
	}
	fixups := chainedFixups(nseg, 3, data, starts, imports)
	exportsAt := linkOff + uint64(len(fixups))
	strAt := exportsAt + 8 // an export trie with no exports: an empty root node
	sigAt := alignUp(strAt+8, 16)
	sigSize := signatureSize(sigAt)
	end := sigAt + sigSize

	var c machoCmds
	// Sections are only for tools: dyld_info and lldb look for the section of an address. The flags
	// of __text are S_ATTR_PURE_INSTRUCTIONS|S_ATTR_SOME_INSTRUCTIONS.
	c.segment("__PAGEZERO", 0, machoBase, 0, 0, 0)
	c.segment("__TEXT", machoBase, textEnd, 0, textEnd, 5,
		machoSect{"__text", machoBase + machoHead, rtAt + rt.textEnd - machoHead, machoHead, 0x80000400})
	c.segment("__RTDATA", machoBase+rtData, data-rtData, rtDataOff, rtFile, 3)
	c.segment("__DATA", machoBase+data, dataEnd-data, dataOff, uint64(len(d)), 3,
		machoSect{"__data", machoBase + data, uint64(len(d)), uint32(dataOff), 0})
	if tls != nil {
		c.segment("__TLSTEXT", machoBase+tlsText, tlsData-tlsText, tlsOff, uint64(len(tls.text)), 5)
		c.segment("__TLSDATA", machoBase+tlsData, linkedit-tlsData, tlsDataOff, tlsDataFile, 3)
	}
	c.segment("__LINKEDIT", machoBase+linkedit, alignUp(end-linkOff, machoPage), linkOff, end-linkOff, 1)
	c.linkeditData(0x80000034, linkOff, uint64(len(fixups))) // LC_DYLD_CHAINED_FIXUPS
	c.linkeditData(0x80000033, exportsAt, 8)                 // LC_DYLD_EXPORTS_TRIE
	c.words(0x2, uint32(strAt), 0, uint32(strAt), 8)         // LC_SYMTAB: no symbols
	c.words(0xb, make([]uint32, 18)...)                      // LC_DYSYMTAB
	c.words(0xe, 12)                                         // LC_LOAD_DYLINKER
	c.str("/usr/lib/dyld")
	c.words(0x1b, 0, 0, 0, 0) // LC_UUID, filled in below
	uuidAt := len(c.b) - 16
	c.words(0x32, 1, 12<<16, 12<<16, 0)     // LC_BUILD_VERSION: macOS 12.0, from which on ld64 writes chained fixups too
	c.words(0x80000028, machoHead, 0, 0, 0) // LC_MAIN: the offset of the entry, the default stack size
	c.words(0xc, 24, 2, 1<<16, 1<<16)       // LC_LOAD_DYLIB: versions 1.0.0
	c.str("/usr/lib/libSystem.B.dylib")
	c.linkeditData(0x1d, sigAt, sigSize) // LC_CODE_SIGNATURE

	head := binary.LittleEndian.AppendUint32(nil, 0xfeedfacf)                     // MH_MAGIC_64
	for _, v := range []uint32{0x0100000c, 0, 2, uint32(c.n), uint32(len(c.b))} { // arm64, MH_EXECUTE
		head = binary.LittleEndian.AppendUint32(head, v)
	}
	head = binary.LittleEndian.AppendUint32(head, 0x200085) // MH_NOUNDEFS|MH_DYLDLINK|MH_TWOLEVEL|MH_PIE
	head = binary.LittleEndian.AppendUint32(head, 0)
	head = append(head, c.b...)
	if len(head) > machoHead {
		return nil, fmt.Errorf("native: no room for the load commands")
	}

	out := make([]byte, sigAt, end)
	copy(out, head)
	for i, w := range p.text {
		binary.LittleEndian.PutUint32(out[machoHead+uint64(i)*4:], w)
	}
	copy(out[rtAt+rt.textStart:], rt.file[rt.textStart:rt.textEnd])
	copy(out[rtDataOff+rtAt+rt.data-rtData:], rt.file[rt.dataOff:])
	copy(out[dataOff:], d)
	if tls != nil {
		copy(out[tlsOff:], tls.text)
		copy(out[tlsDataOff+tlsText+tls.dataAt-tlsData:], tls.data)
	}
	copy(out[linkOff:], fixups)
	out[strAt] = ' ' // the string table starts with an empty name
	// The UUID is a hash of the file, so that the same program gives the same file.
	sum := sha256.Sum256(out)
	sum[6] = sum[6]&0x0f | 0x40
	sum[8] = sum[8]&0x3f | 0x80
	copy(out[32+uuidAt:], sum[:16])
	return appendSignature(out, textEnd), nil
}

type machoSect struct {
	name       string
	addr, size uint64
	off, flags uint32
}

// machoCmds collects load commands.
type machoCmds struct {
	b    []byte
	n    int
	last int // where the last command starts
}

func (c *machoCmds) words(cmd uint32, w ...uint32) {
	c.n++
	c.last = len(c.b)
	c.b = binary.LittleEndian.AppendUint32(c.b, cmd)
	c.b = binary.LittleEndian.AppendUint32(c.b, uint32(8+4*len(w)))
	for _, v := range w {
		c.b = binary.LittleEndian.AppendUint32(c.b, v)
	}
}

// str appends a NUL-terminated string to the last command and pads it to 8 bytes.
func (c *machoCmds) str(s string) {
	c.b = append(c.b, s+"\x00"...)
	for len(c.b)%8 != 0 {
		c.b = append(c.b, 0)
	}
	binary.LittleEndian.PutUint32(c.b[c.last+4:], uint32(len(c.b)-c.last))
}

func (c *machoCmds) linkeditData(cmd uint32, off, size uint64) {
	c.words(cmd, uint32(off), uint32(size))
}

func name16(b []byte, s string) []byte { return append(b, (s + string(make([]byte, 16)))[:16]...) }

func (c *machoCmds) segment(name string, vmaddr, vmsize, fileoff, filesize uint64, prot uint32, sects ...machoSect) {
	le := binary.LittleEndian
	c.n++
	c.last = len(c.b)
	c.b = le.AppendUint32(c.b, 0x19) // LC_SEGMENT_64
	c.b = le.AppendUint32(c.b, uint32(72+80*len(sects)))
	c.b = name16(c.b, name)
	for _, v := range []uint64{vmaddr, vmsize, fileoff, filesize} {
		c.b = le.AppendUint64(c.b, v)
	}
	for _, v := range []uint32{prot, prot, uint32(len(sects)), 0} {
		c.b = le.AppendUint32(c.b, v)
	}
	for _, s := range sects {
		c.b = name16(c.b, s.name)
		c.b = name16(c.b, name)
		c.b = le.AppendUint64(c.b, s.addr)
		c.b = le.AppendUint64(c.b, s.size)
		for _, v := range []uint32{s.off, 4, 0, 0, s.flags, 0, 0, 0} { // aligned to 16 bytes, no relocations
			c.b = le.AppendUint32(c.b, v)
		}
	}
}

// chainedFixups is the data of LC_DYLD_CHAINED_FIXUPS: the names imported from libSystem, and fixups only in
// segment seg (of nseg), which starts at segOff from the header; starts holds the first fixup of each of its pages.
func chainedFixups(nseg, seg int, segOff uint64, starts []uint16, imports []string) []byte {
	le := binary.LittleEndian
	b := make([]byte, 32) // dyld_chained_fixups_header, padded to 8
	img := len(b)         // dyld_chained_starts_in_image
	b = le.AppendUint32(b, uint32(nseg))
	b = append(b, make([]byte, 4*nseg)...)
	for len(b)%8 != 0 {
		b = append(b, 0)
	}
	le.PutUint32(b[img+4+4*seg:], uint32(len(b)-img))
	b = le.AppendUint32(b, uint32(22+2*len(starts))) // dyld_chained_starts_in_segment
	b = le.AppendUint16(b, machoPage)
	b = le.AppendUint16(b, 2) // DYLD_CHAINED_PTR_64
	b = le.AppendUint64(b, segOff)
	b = le.AppendUint32(b, 0)
	b = le.AppendUint16(b, uint16(len(starts)))
	for _, s := range starts {
		b = le.AppendUint16(b, s)
	}
	for len(b)%8 != 0 {
		b = append(b, 0)
	}
	le.PutUint32(b[4:], uint32(img))           // starts_offset
	le.PutUint32(b[8:], uint32(len(b)))        // imports_offset
	le.PutUint32(b[16:], uint32(len(imports))) // imports_count
	le.PutUint32(b[20:], 1)                    // DYLD_CHAINED_IMPORT
	names := []byte{0}
	for _, s := range imports {
		b = le.AppendUint32(b, 1|uint32(len(names))<<9) // the first library; the place of the name
		names = append(append(names, s...), 0)
	}
	le.PutUint32(b[12:], uint32(len(b))) // symbols_offset
	if len(imports) > 0 {
		b = append(b, names...)
		for len(b)%8 != 0 {
			b = append(b, 0)
		}
	}
	return b
}

// The ad-hoc signature, as Go's cmd/internal/codesign writes it: a SuperBlob with one CodeDirectory
// that holds the SHA-256 of every 4 KB page of the file before it.
const (
	csPageBits = 12
	csDirSize  = 88 // the CodeDirectory before the identifier, version 0x20400
)

func signatureSize(codeSize uint64) uint64 {
	pages := (codeSize + 1<<csPageBits - 1) >> csPageBits
	return 12 + 8 + csDirSize + uint64(len(machoID)+1) + pages*sha256.Size
}

func appendSignature(code []byte, textEnd uint64) []byte {
	be := binary.BigEndian
	size := signatureSize(uint64(len(code)))
	pages := (len(code) + 1<<csPageBits - 1) >> csPageBits
	hashAt := csDirSize + len(machoID) + 1
	sig := be.AppendUint32(nil, 0xfade0cc0) // CSMAGIC_EMBEDDED_SIGNATURE
	sig = be.AppendUint32(sig, uint32(size))
	sig = be.AppendUint32(sig, 1)
	sig = be.AppendUint32(sig, 0)  // CSSLOT_CODEDIRECTORY
	sig = be.AppendUint32(sig, 20) // at
	for _, v := range []uint32{
		0xfade0c02, uint32(size - 20), 0x20400, 0x20002, // CSMAGIC_CODEDIRECTORY, length, version, adhoc|linker-signed
		uint32(hashAt), csDirSize, 0, uint32(pages), uint32(len(code)), // hashes, identifier, special and code slots, code limit
	} {
		sig = be.AppendUint32(sig, v)
	}
	sig = append(sig, sha256.Size, 2, 0, csPageBits) // SHA-256, 4 KB pages
	sig = append(sig, make([]byte, 16)...)           // spare, scatter, team, spare
	for _, v := range []uint64{0, 0, textEnd, 1} {   // code limit 64, exec segment base, limit, CS_EXECSEG_MAIN_BINARY
		sig = be.AppendUint64(sig, v)
	}
	sig = append(sig, machoID+"\x00"...)
	for p := 0; p < len(code); p += 1 << csPageBits {
		h := sha256.Sum256(code[p:min(p+1<<csPageBits, len(code))])
		sig = append(sig, h[:]...)
	}
	return append(code, sig...)
}
