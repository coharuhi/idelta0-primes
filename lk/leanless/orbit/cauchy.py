"""Cauchy-Schwarz for signed histories of arbitrary length.
One free relation records possible prefix totals. A terminal record
only needs a predecessor at every nonzero stage. Single-valuedness,
a bound on the number of stages and a coded array are unnecessary.
"""
from functools import cache
from common import *
from leanless.tiny import some,every,many,vs
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def sq(t):return mul(t,t)


def tuple4(xs):return [(z,B) for z in xs]


def record(i,a,b,c,d):
    def join(x,y):return add(mul(x,B),y)
    key=join(join(i,a),b)
    return R(twice(key) if even else key,join(c,d))


def cost(u,v,a,b,c,d):
    return twice(mul(mul(u,v),c)), add(add(mul(sq(u),a),mul(sq(v),b)),twice(mul(mul(u,v),d)))


def reverse(xs):return (*xs[:2],xs[3],xs[2])


def mark(i,terms,form):
    return every(tuple4(terms),IF(record(i,*terms),form))


def quadratic(a,b,c,d):
    return LE(add(sq(c),sq(d)),add(mul(a,b),twice(mul(c,d))))


def enter(u,v,totals):
    return AND(*(LE(*cost(u,v,*data)) for data in (totals,reverse(totals))))


def before():
    a,b,c,d=entries
    A,M,C,D0=old
    prod=mul(x,y)
    plus=AND(EQ(add(C,prod),c),EQ(D0,d))
    minus=AND(EQ(C,c),EQ(add(D0,prod),d))
    return some(tuple4([*old,x,y]),conj(record(i,*old),
                     EQ(add(A,sq(x)),a),EQ(add(M,sq(y)),b),OR(plus,minus)))


def reach(j,statement):
    return many(statement,*[(v,hyp(LT(v,B))) for v in entries])


def close(j,result):
    return intro_all(tuple4(entries),intro(record(j,*entries),result))


def transfer(facts,prev,square):
    ab,bb,direction=facts
    def transition(c_eq,d_eq,index):
        def proof(sign):
            pos=(sign==index)
            orig=(old if sign==0 else reverse(old))
            A,M,C,D0=orig
            chosen=proj(prev,sign)
            diff=mul(x,y)
            p=add(C,diff) if pos else C
            n=D0 if pos else add(D0,diff)
            terms=[add(A,sq(x)),add(M,sq(y)),p,n]
            # In the negative case adding the cross term on the right
            # only makes the estimate easier.
            L,H0=cost(u,v,*terms)
            if pos:
                z=derive(L,H0,chosen,square)
            else:
                z=derive(L,H0,chosen,pa(5,add(add(sq(mul(u,x)),sq(mul(v,y))),twice(mul(mul(u,v),diff)))))
            for k,eq in enumerate([ab,bb,*([c_eq,d_eq] if not sign else [d_eq,c_eq])]):
                z=rw(eq,lambda w:LE(*cost(u,v,*terms[:k],w,*terms[k+1:])),z)
                terms[k]=D.data(eq)[1]
            return z
        return pair(proof(0),proof(1))
    first,second=[hyp(f) for f in W.expr[direction.f][1:]]
    return cases(direction,transition(*split(first),0),transition(*split(second),1))


def bound(initial,step):
    a,b,c,d=entries
    def I(j):return mark(j,entries,enter(u,v,entries))
    eq=use(reach(Z,initial),hyp(record(Z,*entries)))
    def start(sign):
        left0,right0=cost(u,v,a,b,d,d)
        res=derive(left0,right0,pa(5,add(mul(sq(u),a),mul(sq(v),b))))
        def to(z):
            pair0=(z,d) if sign==0 else (d,z)
            return LE(*cost(u,v,a,b,*pair0))
        return rw(flip(eq),to,res)
    base=close(Z,pair(start(0),start(1)))
    row=use(reach(suc(i),at(step,i)),hyp(record(suc(i),*entries)))
    square=P.nonnegative(mul(u,x),mul(v,y))
    def go(*args):
        *ls,info=args
        predecessor,*rest=split(info,4)
        prev=use(many(hyp(I(i)),*zip(old,ls)),predecessor)
        return transfer(rest,prev,square)
    updated=wrap_ex(row,[*old,x,y],go)
    return gens([u,v],induction(i,I(i),base,close(suc(i),updated)))


def finish(ineq):
    a,b,c,d=entries
    def part(sm,bg,lt,sign):
        # bg = sm + e, e > 0. Put u=b+e and v=a+e.
        # The resulting inequality after cancellation is
        # (a+b+2e)e^2 <= (a+b+2e)ab.
        e=V(1244)
        f=IF(LT(sm,bg),Bex(e,suc(bg),EQ(add(sm,e),bg)))
        gap0=use(fact(f,line('pa',4,sm,bg,e)),lt)
        def got(_,eq):
            def zero(q):
                same=combine(flip(eq),lift(flip(q),lambda t:add(sm,t)),pa(1,sm))
                return reject(H(same,lt),LT(Z,e))
            pe=caseZero(e,zero,lambda w:w)
            w=add(add(a,b),twice(e))
            positive=lt_le(
                twice_pos(pe),right(pa(3,twice(e),add(a,b)),D.in_sum(twice(e),add(a,b))))
            f,g=add(b,e),add(a,e)
            raw=gens([u,v],use(reach(i,at(ineq,u,v,i)),hyp(record(i,*entries))))
            h=proj(at(raw,f,g),sign)
            h=rw(flip(eq),lambda t:LE(*cost(f,g,a,b,t,sm)),h)
            narrowed=derive(mul(w,sq(e)),mul(w,mul(a,b)),h)
            main=cancel_times(positive,narrowed)
            j,k=(add(sm,e),sm) if sign==0 else (sm,add(sm,e))
            p=derive(add(sq(j),sq(k)),add(mul(a,b),twice(mul(j,k))),main)
            return rw(eq,lambda t:quadratic(a,b,t,sm) if sign==0 else quadratic(a,b,sm,t),p)
        return get(gap0,e,got)
    def same(eq):
        p=derive(twice(sq(d)),add(mul(a,b),twice(sq(d))),pa(5,mul(a,b)))
        return rw(flip(eq),lambda t:quadratic(a,b,t,d),p)
    return tri(c,d,lambda lt:part(c,d,lt,1),same,lambda lt:part(d,c,lt,0))


def core(limit,tagged=False):
    global Z,B,i,x,y,u,v,entries,old,norm,adj,derive,even
    even=tagged
    norm,adj,derive=setup_normal()
    Z=W.Z
    B=limit
    i,x,y,u,v=vs(1211,5)
    entries,old=vs(1220,4),vs(1230,4)
    a,b,c,d=entries
    first=hyp(mark(Z,entries,EQ(c,d)))
    step=hyp(A(i,mark(suc(i),entries,before())))
    general=bound(first,step)
    result=gen(i,close(i,finish(general)))
    assert result.f==A(i,mark(i,entries,quadratic(*entries)))
    return [first.f,step.f],result


def build(path):
    W.run(path)
    D.Z,D.O=W.Z,W.O
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    assumptions,result=core(V(1210))
    W.finish(gen(B,intros(assumptions,result)))

if __name__=='__main__':build(sys.argv[1])
