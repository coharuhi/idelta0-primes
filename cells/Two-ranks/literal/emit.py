"""Untrusted converter. Use a one-use set trace. Write a literal goal and proof."""
import sys
import struct
import contextlib
import argparse
from pathlib import Path
from collections import OrderedDict
sys.path.append(str(Path(__file__).resolve().parents[1]/'tools'))
from tree import Proof

small=struct.Struct('<H').pack
wide=struct.Struct('<I').pack
tag={k:small(ord(v)) for k,v in zip('id refl eq pa ind cut or and ex all'.split(),'irqpdcoaeu')}
assert len(tag)==10
neg=small(ord('!'))


def external(P,src):
    # This is the separately supplied target. Recover its structural references.
    ids=[0]
    def remap(i):return ids[i] if i>0 else -ids[-i]
    with open(src,encoding='ascii') as f:
        for line in f:
            op,*rest=line.split()
            args=list(map(int,rest))
            if op=='goal':
                assert len(args)==1 and not f.read().strip()
                return remap(args[0])
            key=(op,*args) if op=='v' else (op,*map(remap,args))
            ids.append(P.keys[key])
    raise ValueError('missing goal')


def emit(P,target,dest,out,strict_mode=False,pair_first=False):
    N=P.N-1
    assert P.users[-1]==0 and all(i==1 for i in P.users[1:-1])
    assert P.seq[-1]==(target,) and not P.free[abs(target)]
    chunks=[None]*len(P.expr)
    heads=[None]*len(P.expr)
    hot=OrderedDict()
    budget=768*1024**2 if max(P.size)>4000000 else 128*1024**2
    size=0
    def take(i):
        if i<0:return neg+chunks[-i]
        return chunks[i]
    for i,(op,*args) in enumerate(P.expr[1:],1):
        heads[i]=small(256+args[0] if op=='v' else ord(op))
        if P.size[i]<=8192:
            chunks[i]=heads[i]+(b''.join(map(take,args)) if op!='v' else b'')
    def string(f):
        nonlocal size
        c=chunks[abs(f)]
        if c is not None:return take(f)
        if f in hot:
            hot.move_to_end(f)
            return hot[f]
        stack=[f]
        b=bytearray()
        while stack:
            i=stack.pop()
            if i<0:
                b.extend(neg);i=-i
            if chunks[i] is not None:b.extend(chunks[i])
            elif i in hot:b.extend(hot[i])
            else:
                b.extend(heads[i])
                _,x,y=P.expr[i]
                stack.append(y);stack.append(x)
        assert len(b)==2*P.value(f)
        while hot and size+len(b)>budget:size-=len(hot.popitem(last=False)[1])
        hot[f]=b
        size+=len(b)
        return b
    def write(file,i):
        file.write(wide(P.value(i)))
        file.write(string(i))
    with open(dest,'wb') as file:write(file,target)
    if strict_mode:
        import strict
        return strict.expand(P,write,out,tag,small,pair_first=pair_first)
    todo=[N]
    count=0
    symbols=0
    instr=0
    while todo:
        i=todo.pop()
        if i>0:
            todo.append(-i)
            todo.extend(reversed(P.parents[i]))
            continue
        i=-i
        op,args=P.raw[i]
        out.write(tag[op])
        if op=='pa':
            number,*args=args
            out.write(small(number))
        for a in args:
            write(out,a)
            instr+=P.value(a)
        out.write(small(len(P.seq[i])))
        for f in P.seq[i]:
            write(out,f)
            symbols+=P.value(f)
        count+=1
    out.write(small(0))
    assert count==N and symbols==sum(P.symbols)
    print(f'emitted {count:,} steps, {symbols:,} sequent tokens and {instr:,} rule argument tokens',file=sys.stderr)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('trace')
    a.add_argument('proof')
    a.add_argument('statement')
    a.add_argument('outgoal')
    a.add_argument('--strict',action='store_true')
    a.add_argument('--trim',action='store_true')
    a.add_argument('--pair-first',action='store_true',help='introduce the negative conjunction first in strict identities')
    s=a.parse_args()
    if s.pair_first and not s.strict:a.error('--pair-first requires --strict')
    with contextlib.redirect_stdout(sys.stderr):P=Proof(s.trace,s.proof)
    if s.trim:
        import trim
        trim.run(P)
    emit(P,external(P,s.statement),s.outgoal,sys.stdout.buffer,s.strict,s.pair_first)
