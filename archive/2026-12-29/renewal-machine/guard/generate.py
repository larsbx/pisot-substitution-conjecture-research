"""Reconstruct Images.lean from the pinned ELF text sections."""

def lit(data):
    return '[\n  '+',\n  '.join(', '.join(f'0x{x:02x}' for x in data[i:i+12]) for i in range(0,len(data),12))+']'
def defs(binaries):
    s="import Image\nnamespace Renewal64.Elf\n"
    for i,(b,off,shift) in enumerate(binaries,1):
        for name,addr,end in [('inner',0xe7a7+shift,0xe7d8+shift),('innerExit',0xe736+shift,0xe74d+shift),('image',off,off+186),('first',0xe1e6+shift,0xe240+shift),('second',0xe861+shift,0xe8bf+shift),('check',0xe8bf+shift,0xe8f4+shift),('finish',0xe92a+shift,0xe94f+shift)]:
            s+=f'def {name}{i} : Bytes := '+lit(b[addr:end])+'\n'
    return s+'end Renewal64.Elf\n'
