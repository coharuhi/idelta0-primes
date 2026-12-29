#!/usr/bin/env python3
"""Read the literal goal directly, without the text presentation.
Show prefix tokens, or render them in ordinary mathematical notation.
"""
from array import array
from pathlib import Path
import argparse
import struct
import sys


def parse(path):
    if sys.byteorder!='little':raise RuntimeError('requires little-endian')
    buf=Path(path).read_bytes()
    size=struct.unpack_from('<I',buf)[0]
    t=array('H',buf[4:])
    assert len(t)==size
    end=array('I',[0])*size
    for i in reversed(range(size)):
        c=t[i]
        if 256<=c<8448 or c in b'01':end[i]=i+1
        elif c==ord('!'):end[i]=end[i+1]
        elif c in b'+*=<R|E':end[i]=end[end[i+1]]
        else:raise ValueError((i,c))
    assert end[0]==size
    return t,end


def render(t,end,i,neg=False):
    c=t[i]
    if c==ord('!'):
        yield from render(t,end,i+1,not neg)
        return
    if c>=256:
        assert not neg
        yield 'v'+str(c-256)
        return
    op=chr(c)
    if op in '01':
        assert not neg
        yield op
        return
    a=i+1
    b=end[a]
    if op=='E':
        yield '(∀' if neg else '(∃'
        yield from render(t,end,a)
        yield ' '
        yield from render(t,end,b,neg)
        yield ')'
        return
    if op=='R':
        yield '¬R(' if neg else 'R('
        yield from render(t,end,a)
        yield ','
        yield from render(t,end,b)
        yield ')'
        return
    left=right=False
    if op=='|':
        if neg:op,left,right=' ∧ ',True,True
        elif t[a] in (ord('!'),ord('E')):op,left=' → ',True
        else:op=' ∨ '
    elif neg:
        if op=='=':op='≠'
        elif op=='<':op='≥'
        else:raise ValueError('negated term')
    yield '('
    yield from render(t,end,a,left)
    yield op
    yield from render(t,end,b,right)
    yield ')'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    parser.add_argument('--consequent',action='store_true',help='show only the right disjunct of a top-level implication')
    parser.add_argument('--prefix',action='store_true',help='show the exact symbols in prefix order')
    parser.add_argument('--limit',type=int,default=3000,help='max characters shown, zero for all')
    args=parser.parse_args()
    t,e=parse(args.binary)
    if args.consequent:
        if t[0]!=ord('|'):raise ValueError('expected a top-level disjunction')
        i=e[1]
    else:i=0
    print(e[i]-i,'tokens,',t[i:e[i]].count(ord('R')),'occurrences of R',file=sys.stderr)
    if args.prefix:chunks=((chr(c) if c<256 else 'v'+str(c-256))+' ' for c in t[i:e[i]])
    else:chunks=render(t,e,i)
    n=0
    for x in chunks:
        n+=len(x)
        if args.limit>0 and n>args.limit:
            print('…')
            return
        sys.stdout.write(x)
    print()


if __name__=='__main__':
    sys.setrecursionlimit(40000)
    main()
