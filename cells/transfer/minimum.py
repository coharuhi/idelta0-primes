"""Least witnesses by induction on the absence of earlier witnesses."""
from compact_paths import CompactPaths
from slices import *


def least(ex,x,fn):
    _,a,raw=W.expr[ex.f]
    _,cond,neg=W.expr[-raw]
    b=W.expr[-cond][2]
    def test(t):return W.sub(-neg,a,t)
    d,j,v,y=vs(7600,4)
    def below(t):return Bex(a,t,test(a))
    target=Bex(d,b,AND(test(d),-below(d)))
    # Assuming no minimum below b, all initial segments miss the set.
    # Retain the bound b inside the formula when j runs past b.
    def hit(t):return Bex(a,t,AND(LT(a,b),test(a)))
    def base_bad(lv,data):return absurd(lv,pa(5,v),LT(W.Z,W.Z))
    bad=get(hyp(hit(W.Z)),v,base_bad)
    base=prove_by_contra(hit(W.Z),bad,pa(15,W.Z))
    def found(lv,data):
        lb,yes=split(data)
        def prev(ly,p):
            lj=lt_le(ly,D.from_succ(v,j,lv))
            return give(hit(j),y,lj,pair(lt_trans(ly,lb),p))
        old=get(hyp(below(v)),y,prev)
        first=prove_by_contra(below(v),old,hyp(-hit(j)))
        return give(target,v,lb,pair(yes,first))
    candidate=get(hyp(hit(suc(j))),v,found)
    step=prove_by_contra(hit(suc(j)),candidate,hyp(-target))
    empty=at(induction(j,-hit(j),base,step),b)
    present=get(ex,v,lambda lv,p:give(hit(b),v,lv,pair(lv,p)))
    chosen=prove_by_contra(-target,present,empty)
    return get(chosen,x,lambda lx,p:fn(lx,*split(p)))


class Minimum(CompactPaths):
    choose_first=staticmethod(least)
