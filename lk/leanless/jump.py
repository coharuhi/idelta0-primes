"""Compose a list-existence implication by 16 squarings. No variable exponential."""
from common import *
from leanless.tiny import vs
from leanless.clock import law
from leanless.scale import doublings,squares
from leanless.decay import combine_powers
import polynomial as P
import sys


def exchange(a,b,c):
    return combine(flip(pa(11,a,b,c)),lift(pa(12,a,b),lambda t:mul(t,c)),pa(11,b,a,c))


def reiterate(r,m,j,c,L,pm,profit,initial,step,good,depth=16):
    O,Z=W.O,W.Z
    K=doublings(O,depth)
    a=mul(twice(j),m)
    d,rc,ac=O,r,a
    i,w,v,y=vs(1720,4)
    for _ in range(depth):
        D2,R2,A2=twice(d),mul(rc,rc),mul(ac,ac)
        mid=add(i,d)
        nxt=add(i,D2)
        fin=hyp(LE(nxt,K))
        lw=hyp(LT(w,L))
        prev=hyp(good(i,w))
        limit=left(flip(pa(2,i,d,d)),fin)
        enough=le_le(D.in_sum(mid,d),limit)
        first=law(step,i,w,enough,lw,prev)
        goal=Bex(v,L,AND(good(nxt,v),LE(mul(R2,v),mul(A2,w))))
        def halfway(ly,h):
            x,p=split(h)
            def second(lv,g):
                z,q=split(g)
                up=left(flip(pa(11,rc,rc,v)),P.scale(rc,q))
                down=right(flip(pa(11,ac,ac,w)),P.scale(ac,p))
                bd=le_le(right(exchange(rc,ac,y),up),down)
                valid=rw(pa(2,i,d,d),lambda l:good(l,v),z)
                return give(goal,v,lv,pair(valid,bd))
            return get(law(step,mid,y,limit,ly,x),v,second)
        result=get(first,y,halfway)
        step=gens([i,w],intros([fin.f,lw.f,prev.f],result))
        d,rc,ac=D2,R2,A2
    exact=trans(pa(3,Z,K),pa(1,K))
    one,go=split(initial)
    output=law(step,Z,O,same_le(exact),one,go)
    pM=pm
    for _ in range(depth):
        k=D.data(pM)[1]
        pM=D.L(pa(9,k),D.mul_l(pM,pM))
    M=squares(m,depth)
    J=squares(twice(j),depth)
    prod=combine_powers(twice(j),m,refl(a),depth)
    goal=Bex(v,L,AND(good(K,v),LT(mul(c,v),M)))
    def ready(lv,g):
        z,p=split(g)
        actual=rw(exact,lambda l:good(l,v),z)
        up=right(flip(prod),right(pa(10,ac),p))
        small=left(exchange(c,rc,v),right(flip(pa(11,c,J,M)),P.scale(c,up)))
        low=le_lt(small,D.mul_lt(profit,pM))
        bad=LE(M,mul(c,v))
        final=prove_by_contra(bad,low,P.scale(rc,hyp(bad)))
        return give(goal,v,lv,pair(actual,final))
    return get(output,v,ready)


def main():
    setup('certs/narrow/jump.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O=W.Z,W.O
    K=doublings(O,16)
    r,m,j,c,L,i,w,v=vs(1700,8)
    pm=hyp(LT(Z,m))
    profit=hyp(LT(mul(c,squares(twice(j),16)),squares(r,16)))
    initial=hyp(AND(LT(O,L),R(Z,O)))
    result=Bex(v,L,AND(R(suc(i),v),LE(mul(r,v),mul(mul(twice(j),m),w))))
    step=hyp(All([i,w],chain(LE(suc(i),K),LT(w,L),R(i,w),result)))
    out=reiterate(r,m,j,c,L,pm,profit,initial,step,R)
    W.finish(gens([r,m,j,c,L],intros([pm.f,profit.f,initial.f,step.f],out)))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main()
