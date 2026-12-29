"""Two nested applications of the row sum estimate in the same LK file.
Accumulate the energy of the score table one column at a time. At each
column use the inner estimate again, with weights equal to their own
correlations. Only local observations about the scores are required.
"""
from pathlib import Path
from functools import reduce
from common import *
from leanless.tiny import some,every,many,vs
from leanless.orbit import editing as E,pivot as P
from leanless.orbit.editing import pairid
from leanless.orbit.cauchy import sq
import polynomial as poly
import inst as include
import sys


def tag(i,r,x,y):return E.data(suc(twice(pairid(pairid(i,r),x))),y)


def packed(vals):
    return reduce(lambda t,z:add(mul(t,B),z),vals)


def record(i,r,m,e,b):return tag(i,r,Z,packed([m,e,b]))


def inner(x,y):return tag(I,X,suc(x),y)


def load(path):
    global B,Z,I,X,now,old,n,k,F,W0,aux,init,transit,local,estimate,budget,derive,fee
    B,Z=P.B,P.Z
    I,X=vs(1700,2)
    now,old=vs(1702,3),vs(1705,3)
    n,k=vs(1708,2)
    F,W0=vs(1710,6),vs(1716,4)
    aux=[*old,n,k,*F,*W0]
    derive=P.derive
    fee=mul(P.L,sq(P.p))
    estimate=at(include.copy('bessel',inner,directory=Path(path).parent),B,fee)
    cond=[]
    for _ in range(7):
        f=-W.expr[estimate.f][1]
        cond.append(f)
        estimate=use(estimate,hyp(f))
    local=hyp(All([I,X],conj(*cond)))
    for pr in split(at(local,I,X),7):estimate=cut(pr,estimate)
    assert estimate.ctx=={local.f}
    m,e,b=now
    m0,e0,b0=old
    w,t,q1,q2,y,z=F
    a,u,c,h=W0
    unit=mul(P.p,P.s)
    grid=inner(suc(twice(pairid(n,n))),packed(F))
    row=inner(twice(packed([k,a,u])),packed([c,h]))
    nothing=AND(LE(m,m0),LE(e0,e))
    hit=AND(LE(m,suc(m0)),LE(add(mul(P.Q,e0),unit),mul(P.Q,e)))
    step=conj(record(I,X,*old),grid,row,EQ(w,t),EQ(add(z,a),y),
              EQ(add(h,w),c),LE(mul(u,sq(P.p)),sq(P.s)),
              LE(b,add(b0,w)),OR(nothing,hit))
    init=hyp(A(I,every(P.boxes(now),IF(record(I,Z,*now),AND(EQ(m,Z),EQ(b,Z))))))
    transit=hyp(All([I,X],every(P.boxes(now),IF(record(I,suc(X),*now),some(P.boxes(aux),step)))))
    total=record(P.i,P.p,P.G.F[0],P.e,P.CS.entries[1])
    items=some(P.boxes(P.items),conj(*P.bills()[:7],total))
    budget=hyp(A(P.i,Ball(P.X,B,IF(P.seen(suc(P.i),P.p,P.X),items))))


def inner_bound(ls,parts):
    m0,e0,b0=old
    w,t,q1,q2,y,z=F
    a,u,c,h=W0
    _,grid,row,same,agree,correl,small,_,_=parts
    priced=apply(many(at(estimate,n,k),*zip(F+W0,ls[5:])),grid,row,same,agree)
    def goal(v):
        return LE(add(sq(v),sq(h)),add(mul(u,mul(fee,w)),twice(mul(v,h))))
    raw=rw(flip(correl),goal,priced)
    top=mul(P.L,sq(P.s))
    short=derive(sq(w),mul(w,top),raw,poly.scale(mul(P.L,w),small))
    return caseZero(w,lambda eq:left(eq,pa(5,top)),lambda pos:cancel_times(pos,short))


def totals():
    m,e,b=now
    m0,e0,b0=old
    unit=mul(P.p,P.s)
    def target(x):
        return AND(LE(mul(m,unit),mul(P.Q,e)),LE(b,mul(mul(P.L,x),sq(P.s))))
    def goal(x):return every(P.boxes(now),IF(record(I,x,*now),target(x)))
    def close(x,p):return P.close(now,[record(I,x,*now)],p)
    start=use(P.bounded(at(init,I),now),hyp(record(I,Z,*now)))
    mz,bz=split(start)
    zero=trans(lift(mz,lambda k:mul(k,unit)),trans(pa(12,Z,unit),pa(9,unit)))
    base=close(Z,pair(left(flip(zero),pa(5,mul(P.Q,e))),left(flip(bz),pa(5,mul(mul(P.L,Z),sq(P.s))))))
    moves=use(P.bounded(at(transit,I,X),now),hyp(record(I,suc(X),*now)))
    def go(*args):
        *ls,info=args
        parts=split(info,9)
        prev,inc,take=parts[0],parts[7],parts[8]
        prior=use(many(hyp(goal(X)),*zip(old,ls)),prev)
        score,norm=split(prior)
        cost=inner_bound(ls,parts)
        cap=derive(b,mul(mul(P.L,suc(X)),sq(P.s)),norm,cost,inc)
        def bill(cond,changed):
            count,gain=split(hyp(cond))
            return derive(mul(m,unit),mul(P.Q,e),score,poly.scale(unit,count),
                          gain if changed else poly.scale(P.Q,gain))
        _,no,yes=W.expr[take.f]
        return pair(cases(take,bill(no,False),bill(yes,True)),cap)
    step=close(suc(X),wrap_ex(moves,aux,go))
    return gen(I,induction(X,goal(X),base,step))


def charge(th):
    i,x=P.i,P.X
    req=P.seen(suc(i),P.p,x)
    src=use(P.bounded(at(budget,i),[x]),hyp(req))
    def go(*facts):
        *ls,info=facts
        parts=split(info,8)
        m,e,b=P.G.F[0],P.e,P.CS.entries[1]
        val=many(at(th,i,P.p),(m,ls[3]),(e,ls[-1]),(b,ls[10]))
        z=pack(*parts[:7],use(val,parts[7]))
        pairs=P.boxes(P.items)
        cost=P.bills()
        for d in reversed(range(len(pairs))):
            dest=some(pairs[d:],conj(*cost))
            z=give(dest,pairs[d][0],ls[d],z)
        return z
    out=gen(i,P.close([x],[req],wrap_ex(src,P.items,go)))
    assert out.f==P.budget.f
    return out


def attach(path,point,rules):
    load(path)
    th=totals()
    print('second application',W.total_lines,flush=True)
    lemma=charge(th)
    modified=[budget.f if k==P.budget.f else k for k in rules]
    return cut(lemma,point),modified+[init.f,transit.f,local.f]


if __name__=='__main__':E.build(sys.argv[1],attach)
