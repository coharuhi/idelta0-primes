"""An element avoiding every marked row, from local prefix conditions.
One primitive LK derivation, including the row sum and Cauchy estimates.
The field parameters of the application are arbitrary natural numbers here.
"""
from functools import cache
from common import *
from leanless.tiny import some,every,many,vs
from leanless.orbit import gram as G,cauchy as CS
from proof.library.large_normal import setup_normal
import polynomial as P
import sys
sq=CS.sq


def address(a,b):
    return twice(add(sq(add(a,b)),a))


def seen(j,t,w):
    return R(address(j,t),w)


def marked(j,t):
    return seen(j,t,B)


def boxes(xs):return [(x,B) for x in xs]


def configure():
    # Extend all addresses in the two estimates by the row index i.
    global B,L,p,s,d,Q,i,j,t,X,Y,U,V,e,n,k,K,C,Z,O
    B=G.B
    Z,O=W.Z,W.O
    L,p,s,d,Q=vs(1400,5)
    i,j,t,X,Y,U,V,e,n,k=vs(1410,10)
    K=G.K=twice(mul(d,p))
    C=twice(mul(mul(L,d),sq(Q)))
    def indexed(x,y):return R(suc(address(i,x)),y)
    G.R=CS.R=indexed


def bills():
    m,b1,b2,b3,pos,neg=G.F
    a,b,c,f=CS.entries
    y=mul(p,s)
    return [seen(i,p,U),LE(X,add(U,m)),
            G.code(n,n,G.F),CS.record(k,a,b,c,f),
            EQ(m,b1),EQ(add(neg,a),pos),EQ(add(f,e),c),
            LE(mul(m,y),mul(Q,e)),LE(b,mul(mul(L,p),sq(s)))]


def assumptions(gridtests):
    global small,scale,side,base,across,budget,lower,endpoint,grid,rules,items
    small=hyp(LT(mul(L,C),p))
    scale=hyp(LT(Z,s))
    side=hyp(A(t,Ball(X,B,IF(seen(Z,t,X),EQ(X,Z)))))
    base=hyp(Ball(X,B,IF(seen(L,Z,X),EQ(X,Z))))
    across=hyp(A(t,Ball(Y,B,IF(seen(L,suc(t),Y),Bex(X,B,seen(L,t,X))))))
    items=[U,n,k,*G.F,*CS.entries,e]
    cost=some(boxes(items),conj(*bills()))
    budget=hyp(A(i,Ball(X,B,IF(seen(suc(i),p,X),cost))))
    old=add(X,V)
    new=add(Y,U)
    delta=conj(seen(i,t,U),seen(i,suc(t),V),LE(old,new),
               IF(marked(i,t),LE(suc(old),new)))
    low=some(boxes([U,V]),delta)
    lower=hyp(All([i,t],every(boxes([X,Y]),chain(seen(suc(i),t,X),seen(suc(i),suc(t),Y),low))))
    endpoint=hyp(Bex(X,B,seen(L,p,X)))
    grid=hyp(A(i,conj(*gridtests)))
    rules=[u.f for u in (small,scale,side,base,across,budget,lower,endpoint,grid)]


def close(vars,hs,z):
    return intro_all(boxes(vars),intros(hs,z))


def bounded(pr,terms):return many(pr,*[(x,hyp(LT(x,B))) for x in terms])


def ordered():
    # If an earlier row marks t, the total at t+1 exceeds that at t.
    h=marked(j,t)
    flag=lambda r:Bex(j,r,h)
    def row(r):return [seen(r,t,X),seen(r,suc(t),Y)]
    def I(r):
        q=AND(LE(X,Y),IF(flag(r),LE(suc(X),Y)))
        return every(boxes([X,Y]),chain(*row(r),q))
    ex,ey=[use(bounded(at(side,u),[w]),hyp(seen(Z,u,w))) for u,w in [(t,X),(suc(t),Y)]]
    zero=same_le(trans(ex,flip(ey)))
    none=get(hyp(flag(Z)),j,lambda l,_:absurd(l,pa(5,j),LE(suc(X),Y)))
    start=close([X,Y],row(Z),pair(zero,intro(flag(Z),none)))
    parents=apply(bounded(at(lower,i,t),[X,Y]),*map(hyp,row(suc(i))))
    def step(lu,lv,data):
        old0,old1,delta,current=split(data,4)
        prev=apply(many(hyp(I(i)),(U,lu),(V,lv)),old0,old1)
        mono,past=split(prev)
        increase=derive(X,Y,mono,delta)
        def witness(lj,mark):
            a=use(at(D.last,j,i),lj)
            old=use(past,give(flag(i),j,hyp(LT(j,i)),mark))
            prior=derive(suc(X),Y,old,delta)
            latest=rw(hyp(EQ(j,i)),lambda z:marked(z,t),mark)
            here=derive(suc(X),Y,mono,use(current,latest))
            return cases(a,prior,here)
        gain=get(hyp(flag(suc(i))),j,witness)
        return pair(increase,intro(flag(suc(i)),gain))
    nxt=close([X,Y],row(suc(i)),wrap_ex(parents,[U,V],step))
    return gen(t,induction(i,I(i),start,nxt))


def achieve(order):
    # Either the first r columns have a miss or the charge is at least r.
    w=W.V(1422)
    def miss(r):return Bex(w,r,Ball(j,L,-marked(j,w)))
    def need(r):return Ball(Y,B,chain(seen(L,r,Y),-miss(r),LE(r,Y)))
    def end(r,x,q):return close([x],[seen(L,r,x),-miss(r)],q)
    start=end(Z,Y,pa(5,Y))
    next0=use(bounded(at(across,t),[Y]),hyp(seen(L,suc(t),Y)))
    no=hyp(-miss(suc(t)))
    earlier=get(hyp(miss(t)),w,
        lambda lt,f:give(miss(suc(t)),w,lt_trans(lt,at(D.gt,t)),f))
    none=prove_by_contra(miss(t),earlier,no)
    f=Bex(j,L,marked(j,t))
    here=give(miss(suc(t)),t,at(D.gt,t),hyp(-f))
    hit=prove_by_contra(-f,here,no)
    def inc(lx,same):
        before=apply(inst(hyp(need(t)),X,lx),same,none)
        facts=apply(many(at(order,t,L),(X,lx),(Y,hyp(LT(Y,B)))),same,hyp(seen(L,suc(t),Y)))
        q=use(proj(facts,1),hit)
        return derive(suc(t),Y,before,q)
    z=end(suc(t),Y,get(next0,X,inc))
    return induction(t,need(t),start,z),miss(p)


def positive(q,r):
    a,b=D.data(q)[1],D.data(r)[1]
    return D.L(pa(9,a),D.mul_l(q,r))


def price(estimate,fee):
    _,_,cell,entry,equal,match,sign,score,norm=fee
    m=G.F[0]
    a,b,c,f=CS.entries
    row=apply(bounded(at(estimate,n,k),G.F+CS.entries),cell,entry,equal,match)
    def quadratic(t0):
        return LE(add(sq(t0),sq(f)),add(mul(b,mul(K,m)),twice(mul(t0,f))))
    raw=rw(flip(sign),quadratic,row)
    power=derive(sq(e),mul(b,mul(K,m)),raw)
    def go(big):
        z=mul(p,s)
        u=mul(m,z)
        v=mul(Q,e)
        ma=mul(m,sq(z))
        square=derive(sq(u),sq(v),P.scale(u,score),P.scale(v,score))
        change=P.scale(sq(Q),power)
        use_norm=P.scale(mul(sq(Q),mul(K,m)),norm)
        cap=derive(mul(ma,m),mul(ma,C),square,change,use_norm)
        zp=positive(le_lt(pa(5,mul(L,C)),small),scale)
        return cancel_times(positive(big,positive(zp,zp)),cap)
    return caseZero(m,lambda f0:left(f0,pa(5,C)),go)


def upper(estimate):
    def I(r):return Ball(X,B,IF(seen(r,p,X),LE(X,mul(r,C))))
    def end(r,pr):return close([X],[seen(r,p,X)],pr)
    first=use(bounded(at(side,p),[X]),hyp(seen(Z,p,X)))
    start=end(Z,left(flip(first),pa(5,mul(Z,C))))
    source=use(bounded(at(budget,i),[X]),hyp(seen(suc(i),p,X)))
    def step(*facts):
        *ls,info=facts
        fee=split(info,9)
        prev=use(inst(hyp(I(i)),U,ls[0]),fee[0])
        high=price(estimate,fee)
        for bound in ls:high=cut(bound,high)
        return derive(X,mul(suc(i),C),prev,fee[1],high)
    return induction(i,I(i),start,end(suc(i),wrap_ex(source,items,step)))


def core(path,extra=None):
    global derive
    premises,th=G.core(path,True,configure)
    D.pred,D.last,D.gt,D.zgt=basics()
    _,_,derive=setup_normal()
    if extra:extra()
    assumptions(premises)
    proof=th
    for law in split(at(grid,i),len(premises)):proof=cut(law,proof)
    assert proof.ctx=={grid.f}
    print('estimates',W.total_lines,flush=True)
    order=ordered()
    print('column comparison',W.total_lines,flush=True)
    charge,goal=achieve(order)
    print('coverage charge',W.total_lines,flush=True)
    cap=upper(proof)
    print('row charge',W.total_lines,flush=True)
    def finish0(limit,final):
        under=use(inst(at(cap,L),X,limit),final)
        over=apply(inst(at(charge,p),X,limit),final,hyp(-goal))
        return prove_by_contra(-goal,small,le_le(over,under))
    z=get(endpoint,X,finish0)
    return z


def build(path):
    z=core(path)
    W.finish(gens([B,L,p,s,d,Q],intros(rules,z)))
    print('done',W.total_lines,flush=True)


if __name__=='__main__':build(sys.argv[1])
