"""Independent expansion of text goals. No proof files or converter imports.
The input references need only be local numbers for earlier expressions.
"""
from pathlib import Path
import struct
import sys


def expand(path):
    instructions=[None]
    target=None
    for line in Path(path).read_text('ascii').splitlines():
        op,*args=line.split()
        assert target is None
        a=list(map(int,args))
        if op=='goal':
            target,=a
        elif op=='v':
            number,=a
            assert 0<=number<8192
            instructions.append((256+number,()))
        else:
            assert op in ('0','1','+','*','=','<','R','|','E')
            assert len(a)==(0 if op in ('0','1') else 2)
            assert all(0<abs(i)<len(instructions) for i in a)
            instructions.append((ord(op),a))
    assert target and abs(target)<len(instructions)
    stack=[target]
    word=bytearray()
    while stack:
        i=stack.pop()
        if i<0:word+=b'!\x00'
        code,a=instructions[abs(i)]
        word+=struct.pack('<H',code)
        stack.extend(reversed(a))
    return struct.pack('<I',len(word)//2)+word


if __name__=='__main__':
    if not __debug__:sys.exit('run with assertions enabled')
    for argument in sys.argv[1:]:
        root=Path(argument)
        x=expand(root/'statement.goal')
        assert x==(root/'target.bin').read_bytes(),root
        print(root.name,'goal verified,',(len(x)-4)//2,'symbols')
