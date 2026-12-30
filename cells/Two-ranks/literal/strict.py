"""Untrusted set-to-strict translator. Each formula occurrence in the
output stream is written in full. All identities end in atomic identities.
"""
import sys
import io
from functools import lru_cache


def expand(P,write,out,tag,small,stats_only=False,pair_first=False):
    assert set(P.users[1:-1])=={1} and P.users[-1]==0
    tag={**tag,'w':small(ord('w')),'k':small(ord('k'))}
    chunks={}
    filled=0
    counts=[0,0,0]
    def step(op,args,seq):
        if stats_only:
            counts[0]+=1
            counts[1]+=sum(map(P.value,seq))
            counts[2]+=sum(map(P.value,args[1:] if op=='pa' else args))
            return
        out.write(tag[op])
        if op=='pa':
            m,*args=args
            out.write(small(m))
        for a in args:
            write(out,a)
            counts[2]+=P.value(a)
        out.write(small(len(seq)))
        for f in seq:
            write(out,f)
            counts[1]+=P.value(f)
        counts[0]+=1
    @lru_cache(None)
    def sub(i,x,z):
        if i==x:return z
        if not (P.free[abs(i)]&P.free[x]):return i
        op,u,v=P.expr[abs(i)]
        return (1 if i>0 else -1)*P.keys[op,sub(u,x,z),sub(v,x,z)]
    def produce_id(f):
        op,x,y=P.expr[f]
        if op=='|':
            identity(abs(x))
            step('w',[y],[x,-x,y])
            if pair_first:
                # The two premises have common context x,y. Form the
                # negative conjunction there, then introduce the sum once.
                identity(abs(y))
                step('w',[x],[y,-y,x])
                step('and',[-x,-y],[x,y,-f])
                step('or',[x,y],[f,-f])
                return
            step('or',[x,y],[f,-x])
            identity(abs(y))
            step('w',[x],[y,-y,x])
            step('or',[x,y],[f,-y])
            step('and',[-x,-y],[f,-f])
        elif op=='E':
            identity(abs(y))
            step('ex',[x,y,x],[f,-y])
            step('all',[x,-y,x],[f,-f])
        else:step('id',[f],[f,-f])
    @lru_cache(None)
    def cost0(f):
        start=counts.copy()
        produce_id(f)
        stats=tuple(a-b for a,b in zip(counts,start))
        counts[:]=start
        return stats
    def identity(f):
        nonlocal filled,out
        if stats_only:
            for k,v in enumerate(cost0(f)):counts[k]+=v
            return
        if f in chunks:
            data,stats=chunks[f]
            out.write(data)
            for k,v in enumerate(stats):counts[k]+=v
        elif filled<170_000_000 and 8<=P.size[f]<=2000 and not isinstance(out,io.BytesIO):
            start=counts.copy()
            old,out=out,io.BytesIO()
            produce_id(f)
            data=out.getvalue()
            chunks[f]=(data,[k-v for k,v in zip(counts,start)])
            filled+=len(data)
            out=old
            out.write(data)
        else:produce_id(f)
    def contract(op,args,seq):
        step(op,args,seq)
        if len(set(seq))==len(seq):return
        for f in sorted(set(seq)):
            while seq.count(f)>1:
                seq.remove(f)
                step('k',[f],seq)
    def weaken(seq,extra):
        for f in sorted(extra,key=lambda x:(P.value(x),x)):
            seq.append(f)
            step('w',[f],seq)
    def prove(i):
        op,args=P.raw[i]
        target=list(P.seq[i])
        goal=set(target)
        ps=P.parents[i]
        if not ps:
            if op=='id':identity(abs(args[0]))
            elif op=='eq':
                x,a,b,m=args
                seq=[-P.keys['=',a,b],-sub(m,x,a),sub(m,x,b)]
                assert set(seq)==goal
                contract(op,args,seq)
            else:step(op,args,target)
            return
        left=list(P.seq[ps[0]])
        prove(ps[0])
        if op=='cut':
            a,=args
            right=list(P.seq[ps[1]])
            prove(ps[1])
            left.remove(a);right.remove(-a)
            assert set(left+right)==goal
            contract(op,args,left+right)
        elif op=='and':
            a,b=args
            right=list(P.seq[ps[1]])
            common=(set(left)-{a}) | (set(right)-{b})
            weaken(left,common-(set(left)-{a}))
            prove(ps[1])
            weaken(right,common-(set(right)-{b}))
            c=-P.keys['|',-a,-b]
            assert common|{c}==goal
            contract(op,args,sorted(common)+[c])
        elif op=='or':
            a,b=args
            if a not in left:weaken(left,[a])
            left.remove(a)
            if b not in left:
                # The actual premise still contains a.
                before=left+[a]
                weaken(before,[b])
                left.append(b)
            left.remove(b)
            left.append(P.keys['|',a,b])
            assert set(left)==goal
            contract(op,args,left)
        else:
            assert op in ('all','ex')
            x,f,t=args
            u,v=(1,f) if op=='ex' else (-1,-f)
            new=u*P.keys['E',x,v]
            left.remove(sub(f,x,t))
            left.append(new)
            assert set(left)==goal
            contract(op,args,left)
    sys.setrecursionlimit(300000)
    prove(P.N-1)
    if stats_only:return counts
    out.write(small(0))
    print("STRICT emitted %d steps, %d sequent tokens and %d rule argument tokens"%tuple(counts),
          file=sys.stderr)
