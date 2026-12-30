"""Make a particular missed prefix edit available by bounded minimization."""
from prefix_edit import *


def first(ex,x,fn):
    """From an existential bounded by b choose its least witness.
    Retain the source binder on the negative existential to the left.
    """
    _,a,raw=W.expr[ex.f]
    _,cond,neg=W.expr[-raw]
    b=W.expr[-cond][2]
    def test(t):return W.sub(-neg,a,t)
    def available(t):return Bex(a,t,test(a))
    d,j,v=vs(6579,3)
    def least(t):return Bex(d,t,AND(test(d),-available(d)))
    def inv(t):return OR(-available(t),least(t))
    # The base and the no-hit branch prove the negative existential
    # by deriving a fixed contradiction under its witness.
    def deny(t,refute):
        bad=get(hyp(available(t)),v,refute)
        return prove_by_contra(available(t),bad,pa(15,W.Z))
    bottom=LT(W.Z,W.Z)
    empty=deny(W.Z,lambda lv,g:absurd(lv,pa(5,v),bottom))
    base=ors(empty,least(W.Z))
    absent=hyp(-available(j))
    def hit(yes):
        found=give(least(suc(j)),j,next_gt(j),pair(yes,absent))
        return ors(found,-available(suc(j)),False)
    def skip(no):
        def blocked(lv,g):
            prev=give(available(j),v,hyp(LT(v,j)),g)
            here=rw(hyp(EQ(v,j)),test,g)
            return cases(use(at(D.last,v,j),lv),absurd(prev,absent,bottom),absurd(here,no,bottom))
        return ors(deny(suc(j),blocked),least(suc(j)))
    keep=get(hyp(least(j)),v,lambda lv,g:give(least(suc(j)),v,lt_trans(lv,next_gt(j)),g))
    step=cases(hyp(inv(j)),decide(test(j),hit,skip),ors(keep,-available(suc(j)),False))
    both=at(induction(j,inv(j),base,step),b)
    some0=cases(both,absurd(ex,hyp(-available(b)),least(b)),hyp(least(b)))
    return get(some0,x,lambda lx,p:fn(lx,*split(p)))


def previous(D0,c,h,x):
    v,j,y=vs(402,3)
    def possible(u,k):return AND(dy(k),Bex(y,D0.N,D0.missing(u,k,y)))
    before=-Bex(v,c,Bex(j,D0.top,possible(v,j)))
    earlier=-Bex(j,h,possible(c,j))
    lower=-Bex(y,x,D0.missing(c,h,y))
    return [before,earlier,lower]


def picked(D0,c,h,x):
    return conj(dy(h),D0.missing(c,h,x),*previous(D0,c,h,x))


def first_edit(D0,miss):
    select=getattr(D0.t,'choose_first',first)
    c,h,x=vs(6582,3)
    target=some([(c,D0.N),(h,D0.top),(x,D0.N)],picked(D0,c,h,x))
    def old(lc,choices,prior):
        def at_h(lh,request,less):
            step,replacements=split(request)
            def got(lx,failure,lower):
                data=pack(step,failure,prior,less,lower)
                return put(target,[(c,lc),(h,lh),(x,lx)],data)
            return select(replacements,x,got)
        return select(choices,h,at_h)
    result=select(miss,c,old)
    stats('lexicographically least missed edit')
    return result


def prove(C):
    t=Public(C)
    t.readers()
    a=first_edit(t.big,t.for_long)
    b=gen(t.level,first_edit(t.little,at(t.for_short,t.level)))
    return close(t.params(),[t.two,t.space,*t.numbers],pack(t.raw_family,a,b))


if __name__=='__main__':export(prove,*sys.argv[1:])
