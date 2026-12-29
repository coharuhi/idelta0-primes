"""Ordinary LK for balanced tuples formed with P(a,b)=(a+b+1)(a+b)+b.
The inequalities and injectivity are uniform in the components.
"""
from functools import cache
from common import *
import sys


def paircode(a,b):
    s=add(a,b)
    return add(mul(suc(s),s),b)


def encode(xs):
    n=len(xs)
    if n==1:return xs[0]
    assert n>0
    return paircode(encode(xs[:n//2]),encode(xs[n//2:]))


def algebra():
    a,b,c,d=xs=list(map(V,range(107,111)))
    s,t=add(a,b),add(c,d)
    u=paircode(a,b)
    v=paircode(c,d)
    p=le_le(D.factor(at(D.zgt,s),s),D.in_sum(mul(suc(s),s),b))
    def second(a,b):return right(pa(3,b,a),D.in_sum(b,a))
    bounds=gens([a,b],pair(le_le(D.in_sum(a,b),p),le_le(second(a,b),p)))
    e=hyp(EQ(u,v))
    def less(a,b,c,d,lt):
        s,t=add(a,b),add(c,d)
        hi=H(flip(D.succmul(suc(s),s)),D.add_l(mul(suc(s),s),D.bounded_succ(second(a,b))))
        pt=le_lt(pa(5,s),lt)
        le=prove_by_contra(LT(t,suc(s)),lt,D.from_succ(t,s,hyp(LT(t,suc(s)))))
        up=le_le(D.times_l(at(D.zgt,s),le),D.times_r(weak_lt(add_lt(lt,W.O)),pt))
        return lt_le(hi,le_le(up,D.in_sum(mul(suc(t),t),d)))
    def deny(i,j,eq):
        f=L(eq,less(*i,j))
        return absurd(f,pa(15,D.data(f)[0]),EQ(s,t))
    st=tri(s,t,lambda l:deny(xs,l,e),lambda f:f,lambda l:deny([c,d,a,b],l,flip(e)))
    bd=cancel_left(trans(e,lift(flip(st),lambda x:add(mul(suc(x),x),d))),b,d)
    ac=cancel_left(combine(pa(3,b,a),st,pa(3,c,d),lift(flip(bd),lambda x:add(x,c))),a,c)
    both=gens(xs,intro(e.f,pair(ac,bd)))
    return bounds,both


def bounds(th,xs):
    def go(lim,xs):
        if len(xs)==1:return [D.bounded_succ(lim)]
        cut=len(xs)//2
        a,b=xs[:cut],xs[cut:]
        l,r=split(at(th,encode(a),encode(b)))
        return go(le_le(l,lim),a)+go(le_le(r,lim),b)
    return go(pa(15,encode(xs)),xs)


def decode(th,xs,ys,e):
    if len(xs)==1:return [e]
    cut=len(xs)//2
    a,b,c,d=xs[:cut],xs[cut:],ys[:cut],ys[cut:]
    l,r=split(use(at(th,*map(encode,[a,b,c,d])),e))
    return decode(th,a,c,l)+decode(th,b,d,r)


def main(path,n):
    setup(path)
    xs=list(map(V,range(400,400+n)))
    ys=list(map(V,range(1400,1400+n)))
    small,same=algebra()
    eq=hyp(EQ(encode(xs),encode(ys)))
    result=pack(*decode(same,xs,ys,eq))
    proof=pair(gens(xs,pack(*bounds(small,xs))),gens(xs+ys,intro(eq.f,result)))
    W.finish(proof)


if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
