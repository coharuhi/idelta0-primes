"""One equality transport for a tuple of weight parameters.

Prove the induction on syntax under the *single* premise that the parameter
lists agree. Only atoms require successive literal equality inferences.
"""
from functools import cache
from common import *


def simultaneous(src,dst,hypotheses):
    assert len(set(src+dst))==len(src)+len(dst)
    table=dict(zip(src,dst))
    bits={W.masks[x]:x for x in src}
    changed=sum(bits)
    all_eq=pack(*hypotheses)
    E0=all_eq.f
    both=split(hyp(E0),len(src))
    parts=dict(zip(src,both))
    @cache
    def negpart(u):return flip(parts[u])
    @cache
    def translate(f):
        if f<0:return -translate(-f)
        if not (W.masks[f]&changed):return f
        if f in table:return table[f]
        op,a,b=W.expr[f]
        if op=='E':assert a not in table and a not in dst
        return W.syntax(op,translate(a),translate(b))
    @cache
    def exchange(f,forward):
        # The sequent is -E0, -source, destination.
        if f<0:return exchange(-f,not forward)
        g=translate(f)
        if g==f:return line('w',identity(f),-E0)
        op,x,y=W.expr[f]
        l,r=translate(x),translate(y)
        if not forward:x,y,l,r=l,r,x,y
        if op=='E':
            assert x==l
            p=exchange(W.expr[f][2],forward)
            return line('all',line('ex',p,l,r,l),x,-y,x)
        if op=='|':
            a,b=W.expr[f][1:]
            p=line('or',line('w',exchange(a,forward),r),l,r)
            q=line('or',line('w',exchange(b,forward),l),l,r)
            return line('and',p,q,-x,-y)
        assert op in ('<','R','=')
        current=f
        take=W.masks[f]&changed
        steps=[]
        while take:
            bit=take&-take
            u=bits[bit];v=table[u]
            next0=sub(current,u,v)
            if forward:
                step=line('cut',parts[u].n,line('eq',u,u,v,current),parts[u].f)
                steps.append((current,next0,step))
            else:
                eq=negpart(u)
                step=line('cut',eq.n,line('eq',u,v,u,current),eq.f)
                steps.append((next0,current,step))
            current=next0
            take-=bit
        assert current==g
        if not forward:steps.reverse()
        _,end,p=steps[0]
        for a,b,q in steps[1:]:
            assert a==end
            p=line('c',line('cut',p,q,a),-E0)
            end=b
        return p
    @cache
    def pull(f):
        g=translate(f)
        if f==g:return hyp(f)
        assert g!=E0
        p=Fact(f,frozenset({E0,g}),exchange(f,False))
        return cut(all_eq,p)
    return translate,pull
