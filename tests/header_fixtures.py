"""Minimal PE and ELF images for header-only tests."""
import struct

def put16(b: bytearray, o: int, v: int) -> None: struct.pack_into("<H", b, o, v)
def put32(b: bytearray, o: int, v: int) -> None: struct.pack_into("<I", b, o, v)


def minimal_pe() -> bytes:
    b = bytearray(0x400); b[:2] = b"MZ"; put32(b, 0x3C, 0x80); b[0x80:0x84] = b"PE\0\0"
    put16(b,0x84,0x14C); put16(b,0x86,1); put16(b,0x94,224); put16(b,0x96,0x0102)
    o=0x98; put16(b,o,0x10B); put32(b,o+4,0x200); put32(b,o+16,0x1000); put32(b,o+20,0x1000); put32(b,o+24,0x2000)
    put32(b,o+28,0x400000); put32(b,o+32,0x1000); put32(b,o+36,0x200); put16(b,o+40,6); put16(b,o+48,6)
    put32(b,o+56,0x2000); put32(b,o+60,0x200); put16(b,o+68,3); put32(b,o+72,0x100000); put32(b,o+76,0x1000)
    put32(b,o+80,0x100000); put32(b,o+84,0x1000); put32(b,o+92,16)
    sh=o+224; b[sh:sh+8]=b".text\0\0\0"; put32(b,sh+8,0x100); put32(b,sh+12,0x1000); put32(b,sh+16,0x200); put32(b,sh+20,0x200); put32(b,sh+36,0x60000020)
    b[0x200] = 0xC3
    return bytes(b)


def minimal_elf() -> bytes:
    b=bytearray(0x200); b[:16]=b"\x7fELF"+bytes([2,1,1,0])+bytes(8)
    struct.pack_into("<HHIQQQIHHHHHH", b, 16, 2, 62, 1, 0x400080, 64, 0, 0, 64, 56, 1, 64, 0, 0)
    struct.pack_into("<IIQQQQQQ", b, 64, 1, 5, 0, 0x400000, 0x400000, 0x200, 0x200, 0x1000)
    b[0x80] = 0xC3
    return bytes(b)
