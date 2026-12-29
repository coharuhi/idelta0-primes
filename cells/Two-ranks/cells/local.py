"""The merge inequality from predecessor laws for three tables.
No additional calculus rules. Works for every free relation supplying
partial sums. The connection to field evaluations remains a separate proof.
"""
from common import *
from leanless.tiny import some,every,many,vs
from proof.library.large_normal import setup_normal
import polynomial as P
from pathlib import Path
import sys
sys.setrecursionlimit(50000)


def prod(x,*ys):
    for y in ys:x=mul(x,y)
    return x


def sq(x):return mul(x,x)


def sum0(*xs):
    x=xs[0]
    for y in xs[1:]:x=add(x,y)
    return x


def setup_local(path):
    global Z,O,q,K,P0,T,U,B,M,Vpay,Wgt,E,j,front,prior,extra,norm,adj,derive
    setup(str(path))
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O=W.Z,W.O
    q,K,P0,T,U,B,M,Vpay,Wgt,E=vs(310,10)
    j=V(330)
    front=vs(340,3)
    prior=vs(350,3)
    extra=vs(360,2)
    norm,adj,derive=setup_normal()


def params(xs):return [(x,B) for x in xs]


def record(i,kind,xs):
    # Three relations represented at residues 0,1,2 modulo three.
    key=mul(suc(twice(O)),i)
    for _ in range(kind):key=suc(key)
    y=xs[0]
    for x in xs[1:]:y=add(mul(y,B),x)
    return R(key,y)


def fold(kind,n,k,law,test,start,advance):
    now=front[:n]
    old=prior[:n]
    bump=extra[:k]
    def row(i,pred):return every(params(now),IF(record(i,kind,now),pred))
    def I(i):return row(i,test(i,*now))
    def finish(i,result):
        return intro_all(params(now),intro(record(i,kind,now),result))
    def read(proof,i):return use(many(proof,*[(x,hyp(LT(x,B))) for x in now]),hyp(record(i,kind,now)))
    zero=[EQ(Z,x) for x in now]
    init=hyp(row(Z,conj(*zero)))
    moves=law(now,old,bump)
    prev=some(params(old+bump),conj(record(j,kind,old),*moves))
    step=hyp(A(j,row(suc(j),prev)))
    usual=read(init,Z)
    e0=split(usual,n)
    first=start()
    for i,eq0 in enumerate(e0):
        first=rw(eq0,lambda z:test(Z,*now[:i],z,*([Z]*(n-i-1))),first)
    assert first.f==test(Z,*now)
    def back(*args):
        *bounds,body=args
        rec,*facts=split(body,1+len(moves))
        already=use(many(hyp(I(j)),*zip(old,bounds[:n])),rec)
        proof=advance(already,old,bump,now,facts)
        assert proof.f==test(suc(j),*now)
        return proof
    second=wrap_ex(read(at(step,j),suc(j)),old+bump,back)
    result=induction(j,I(j),finish(Z,first),finish(suc(j),second))
    return [init.f,step.f],result


def ident_le(a,b):return same_le(norm(a,b))


def left_cell():
    # A and V are the number of representatives and the sum of clipped
    # weights. Prove a tangent bound using the fixed final total M.
    def law(now,old,bump):
        a,y=now
        b,v=old
        x,=bump
        return [LE(x,K),EQ(add(b,x),a),EQ(add(v,twice(mul(K,x))),add(y,sq(x)))]
    def tangent(i,a,y):
        return (add(mul(sq(q),y),twice(prod(q,M,a))),
                add(twice(prod(sq(q),K,a)),prod(i,sq(M))))
    def test(i,a,y):return AND(LE(a,mul(i,K)),LE(*tangent(i,a,y)))
    def start():return pair(ident_le(Z,mul(Z,K)),ident_le(*tangent(Z,Z,Z)))
    def advance(prev,old,bump,now,facts):
        b,v=old
        x,=bump
        a,y=now
        lx,ex0,ey=facts
        size,prior0=split(prev)
        bound=adj(plus_bounds(size,lx),add(b,x),mul(suc(j),K))
        bound=left(ex0,bound)
        # Exactly (q*x-M)^2 plus the prior defect.
        lhs,rhs=tangent(suc(j),add(b,x),y)
        target=derive(lhs,rhs,prior0,P.nonnegative(mul(q,x),M),
                      P.scale(sq(q),same_le(flip(ey))))
        target=rw(ex0,lambda t:LE(*tangent(suc(j),t,y)),target)
        return pair(bound,target)
    return fold(0,2,1,law,test,start,advance)


def clip(m,b,lim,choice):
    # 2Km+b^2 <= 2Kb+m^2 if m<=b<=K or b=K
    def goal(x):return LE(add(twice(mul(K,m)),sq(x)),add(twice(mul(K,x)),sq(m)))
    def large(eq):
        return rw(flip(eq),goal,derive(add(twice(mul(K,m)),sq(K)),add(twice(sq(K)),sq(m)),P.nonnegative(m,K)))
    def smaller(le):
        def equal(eq):return rw(eq,goal,pa(15,add(twice(mul(K,m)),sq(m))))
        def lt(h):
            z=V(380)
            f=IF(LT(m,b),Bex(z,suc(b),EQ(add(m,z),b)))
            def take(_,eq):
                target=goal(add(m,z))
                rhs,lhs=W.expr[-target][1:]
                result=derive(lhs,rhs,P.scale(twice(z),left(flip(eq),lim)),pa(5,sq(z)))
                return rw(eq,goal,result)
            return get(use(fact(f,line('pa',4,m,b,z)),h),z,take)
        return with_le(le,lt,equal)
    return cases(choice,smaller(hyp(LE(m,b))),large(hyp(EQ(b,K))))


def right_cell():
    # A, C, W are the total of raw loads, the sum of their squares, and
    # the payment from clipped loads.
    def law(now,old,bump):
        a,c,w=now
        u,s,v=old
        m,b=bump
        return [LE(b,K),OR(LE(m,b),EQ(b,K)),EQ(add(u,m),a),EQ(add(s,sq(m)),c),
                EQ(add(v,twice(mul(K,b))),add(w,sq(b)))]
    def test(i,a,c,w):return LE(twice(mul(K,a)),add(c,w))
    def start():return ident_le(twice(mul(K,Z)),add(Z,Z))
    def advance(prev,old,bump,now,facts):
        u,s,v=old
        a,c,w=now
        m,b=bump
        lim,ch,ea,ec,ew=facts
        paid=clip(m,b,lim,ch)
        lhs=twice(mul(K,add(u,m)))
        rhs=add(add(s,sq(m)),w)
        got=derive(lhs,rhs,prev,paid,same_le(ew))
        return rw(ec,lambda t:test(Z,a,t,w),rw(ea,lambda t:test(Z,t,add(s,sq(m)),w),got))
    return fold(1,3,2,law,test,start,advance)


def pair_row():
    # Off-diagonal collision count through a prefix of ordered pairs,
    # counting zero at the diagonal slots.
    def law(now,old,bump):
        return [LE(bump[0],T),EQ(add(old[0],bump[0]),now[0])]
    def test(i,z):return LE(z,mul(i,T))
    def start():return ident_le(Z,mul(Z,T))
    def advance(prev,old,bump,now,facts):
        return left(facts[1],adj(plus_bounds(prev,facts[0]),
                                  add(old[0],bump[0]),mul(suc(j),T)))
    return fold(2,1,1,law,test,start,advance)


def final(path):
    setup_local(path)
    hypotheses=[]
    def at_end(kind,builder,idx,xs):
        clauses,body=builder()
        marker=record(idx,kind,xs)
        bounds=[LT(x,B) for x in xs]
        hypotheses.extend([*clauses,*bounds,marker])
        return use(many(at(body,idx),*[(x,hyp(b)) for x,b in zip(xs,bounds)]),hyp(marker))
    total=mul(P0,M)
    size,tan=split(at_end(0,left_cell,q,[M,Vpay]))
    earn=at_end(1,right_cell,mul(P0,q),[total,add(total,E),Wgt])
    loss=at_end(2,pair_row,sq(M),[E])
    qq=LT(Z,q)
    room=LE(prod(U,q,K),P0)
    slope=LE(mul(q,T),add(P0,U))
    hypotheses[0:0]=[qq,room,slope]
    # q V + M^2 <= 2qKM and 2KPM <= W+PM+E.
    base=cancel_times(hyp(qq),derive(mul(q,add(mul(q,Vpay),sq(M))),
                        mul(q,twice(prod(q,K,M))),tan))
    # q E <= P M^2 + P q K.
    partial=derive(mul(q,E),add(prod(P0,sq(M)),prod(P0,q,K)),
              P.scale(q,loss),P.scale(sq(M),hyp(slope)),P.scale(mul(U,M),size),
              P.scale(M,hyp(room)),P.scale(P0,size))
    lhs=mul(P0,Vpay)
    rhs=add(Wgt,twice(prod(P0,q,K)))
    paid=cancel_times(hyp(qq),derive(mul(q,lhs),mul(q,rhs),
             P.scale(P0,base),P.scale(q,earn),partial,P.scale(mul(q,P0),size),
             P.scale(prod(P0,q,K),use(pa(7,q),hyp(qq)))))
    hs=list(dict.fromkeys(hypotheses))
    statement=gens([q,K,P0,T,U,B,M,Vpay,Wgt,E],intros(hs,paid))
    finish(statement)
    print("raw merge derivation",W.proofs)


if __name__=='__main__':final(sys.argv[1])
