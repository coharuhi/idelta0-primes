"""Last induction with local comparisons only, including overlaps.
All tables are slices of the one free binary relation, away from its input rectangle.
"""
from leanless.quarters import *


def fold_proof(reveal=False):
    Z,O=W.Z,W.O
    n,h,q,J,K,E=xs=vs(1950,6)
    m,u,v=shape(n,h)
    g=copy_rows(n,h)
    pos,room,large,short,pe=map(hyp,[LT(Z,n),LE(n,h),LE(times(8,O),q),LE(J,q),LT(Z,E)])
    fwd,_,_,reflect=split(prove(n,h,pos,room),4)
    q3=cube(q)
    q6=P.square(q3)
    L=mul(q3,E)
    B=mul(q6,L)
    T=twice(B)
    C=suc(mul(q,mul(T,B)))
    err=mul(q6,P.square(E))
    def posprod(px,py):return D.L(pa(9,D.data(px)[1]),D.mul_l(px,py))
    pq=lt_le(twice_pos(twice_pos(twice_pos(pa(6)))),large)
    p3=posprod(pq,posprod(pq,pq))
    pl=posprod(p3,pe)
    pb=posprod(posprod(p3,p3),pl)
    profit,budget=scalar(q,J,E,L,B,large,short,pe)
    norm,adj,derive=setup_normal()
    # q*(q+2)*err <= B*E
    one=use(pa(7,q),pq)
    zeros=pa(5,times(5,O))
    three=derive(times(3,O),q,zeros,large)
    slack=derive(mul(q,add(mul(q,err),twice(err))),mul(B,E),
           P.scale(twice(mul(q,err)),one),P.scale(mul(P.square(q),err),three))
    j,x,w,y,a,p=vs(1980,6)
    k,r,b,b0,c,X,Y,X0,Y0,d,t,z,z0,U,V,H=vs(2040,16)
    def score(i,x,t):return R(times(4,x),add(n,add(mul(i,suc(B)),t)))
    def bound(i):return add(L,mul(suc(twice(i)),E))
    def claim(i):return every([(x,K),(w,suc(B))],IF(score(i,x,w),LE(w,bound(i))))
    # The outer coordinate is the pair (level, parent id). K denotes the root.
    def local(i,x,k):
        return amp.code(suc(q),amp.code(suc(K),i,x),k)
    def cover(i,x,k,w):return R(suc(times(4,local(i,x,k))),add(n,w))
    def balance(i,x,k,c,X,Y):
        return R(times_addr(local(i,x,k),c,2),add(n,amp.code(C,X,Y)))
    def times_addr(addr,c,kind):
        return add(times(4,amp.code(suc(q),addr,c)),times(kind,O))
    def overlap(i,x,k,c,d,z):
        row=times_addr(amp.code(suc(q),local(i,x,k),c),d,3)
        return R(row,add(n,z))
    if reveal:
        from leanless.reveals import build
        comparisons,derive_bill,lg=build(n,q,B,E,C)
        assert lg.f==large.f
    def label(i,x,k,c,d):return times_addr(amp.code(suc(q),local(i,x,k),c),d,3)
    def chain(i,x,k,c,a,z):
        def hit(d,z):return overlap(i,x,k,c,d,z)
        by_pair=some([(z0,C),(U,suc(B)),(V,suc(B))],
            conj(hit(d,z0),LE(U,add(a,E)),LE(V,add(a,E)),
                 comparisons(label(i,x,k,c,d),t,z0,U,V) if reveal else LE(t,add(z0,add(twice(mul(U,V)),err)))))
        return conj(hit(c,z),Ball(t,C,IF(hit(Z,t),LE(t,Z))),
                  every([(d,c),(t,C)],IF(hit(suc(d),t),by_pair)))
    def roll(i,x,k,a,p):
        def state(c,X,Y):return balance(i,x,k,c,X,Y)
        change=some([(X0,C),(Y0,C),(H,suc(B)),(z,C)],
            conj(state(c,X0,Y0),LE(X,add(X0,add(mul(T,H),err))),
                 LE(add(Y0,mul(T,H)),add(Y,add(z,err))),chain(i,x,k,c,a,z)))
        points=[(X,C),(Y,C)]
        return conj(every(points,IF(state(Z,X,Y),LE(X,Y))),
                    every([(c,q),*points],IF(state(suc(c),X,Y),change)),
                    some(points,AND(state(q,X,Y),LE(add(mul(T,p),Y),add(X,mul(T,a))))))
    def pieces(i,x,r,w):
        data=some([(b0,suc(B)),(y,K),(a,suc(B)),(p,suc(mul(q,B)))],
             conj(cover(i,x,k,b0),score(i,y,a),LE(mul(q,b),add(mul(q,b0),add(p,E))),
                  roll(i,x,k,a,p)))
        return conj(cover(i,x,r,w),Ball(b,suc(B),IF(cover(i,x,Z,b),LE(b,Z))),
                every([(k,r),(b,suc(B))],IF(cover(i,x,suc(k),b),data)))
    original=amp.collision(m,n)
    padded=amp.collision(u,v,g)
    base=hyp(every([(x,K),(w,suc(B))],IF(score(Z,x,w),OR(LE(w,add(L,E)),padded))))
    step=hyp(every([(j,J),(x,K),(w,suc(B))],IF(score(suc(j),x,w),pieces(j,x,q,w))))
    last=hyp(IF(amp.total(u,v,g),some([(r,suc(q)),(w,suc(B))],
               conj(EQ(times(4,r),times(3,q)),LE(L,add(w,E)),pieces(J,K,r,w)))))
    total=hyp(amp.total(m,n))
    # Fix a pair of rows and a child, then telescope the overlap with its predecessors.
    cost=add(twice(P.square(add(a,E))),err)
    def overlap_bound():
        data=hyp(chain(j,x,k,c,a,z))
        end,initial,peel=split(data,3)
        def hit(d,t):return overlap(j,x,k,c,d,t)
        def inv(d):
            return IF(LE(d,c),Ball(t,C,IF(hit(d,t),LE(t,mul(d,cost)))))
        lt=hyp(LT(t,C))
        first=law(initial,t,lt,hyp(hit(Z,t)))
        first=right(norm(Z,mul(Z,cost)),first)
        first=intro(LE(Z,c),intro_all([(t,C)],intro(hit(Z,t),first)))
        guard=hyp(LE(suc(d),c))
        ld=lt_le(at(D.gt,d),guard)
        after=hyp(hit(suc(d),t))
        prev=use(hyp(inv(d)),weak_lt(ld))
        def pair(lz,lU,lV,f):
            old,left1,right1,inc=split(f,4)
            if reveal:inc=law(derive_bill,label(j,x,k,c,d),t,z0,U,V,inc)
            before=law(prev,z0,lz,old)
            return derive(t,mul(suc(d),cost),before,inc,
                      P.scale(twice(V),left1),P.scale(twice(add(a,E)),right1))
        inc=wrap_ex(law(peel,d,ld,t,lt,after),[z0,U,V],pair)
        cont=intro(guard.f,intro_all([(t,C)],intro(after.f,inc)))
        allrows=induction(d,inv(d),first,cont)
        return law(allrows,c,pa(15,c),z,hyp(LT(z,C)),end),data
    inner,inner_data=overlap_bound()
    # Second induction keeps the discrepancy of the two cumulative scores.
    fee=add(mul(q,cost),twice(err))
    def telescope():
        data=hyp(roll(j,x,k,a,p))
        start,advance,end=split(data,3)
        def state(c,X,Y):return balance(j,x,k,c,X,Y)
        points=[(X,C),(Y,C)]
        def inv(c):
            return IF(LE(c,q),every(points,IF(state(c,X,Y),LE(X,add(Y,mul(c,fee))))))
        lX,lY=hyp(LT(X,C)),hyp(LT(Y,C))
        init=law(start,X,lX,Y,lY,hyp(state(Z,X,Y)))
        init=right(norm(Y,add(Y,mul(Z,fee))),init)
        first=intro(LE(Z,q),intro_all(points,intro(state(Z,X,Y),init)))
        guard=hyp(LE(suc(c),q))
        lc=lt_le(at(D.gt,c),guard)
        prior=use(hyp(inv(c)),weak_lt(lc))
        after=hyp(state(suc(c),X,Y))
        def one(lx,ly,lh,lz,f):
            old,splitoff,adjoin,list0=split(f,4)
            distance=law(prior,X0,lx,Y0,ly,old)
            assert list0.f==inner_data.f
            bill=cut(lz,cut(list0,inner))
            return derive(X,add(Y,mul(suc(c),fee)),distance,splitoff,adjoin,
                    bill,P.scale(cost,weak_lt(lc)))
        inc=wrap_ex(law(advance,c,lc,X,lX,Y,lY,after),[X0,Y0,H,z],one)
        cont=intro(guard.f,intro_all(points,intro(after.f,inc)))
        allstates=induction(c,inv(c),first,cont)
        final=law(allstates,q,pa(15,q))
        def close(lx,ly,both):
            sy,finish=split(both)
            covered=law(final,X,lx,Y,ly,sy)
            return derive(mul(T,p),add(mul(T,a),
                     add(twice(mul(P.square(q),P.square(add(a,E)))),mul(B,E))),
                     covered,finish,slack)
        return wrap_ex(end,[X,Y],close),data
    risk,risk_data=telescope()
    # Now bound the union of an arbitrary initial segment of the children.
    def union_bound():
        small=hyp(LE(j,J))
        premise=hyp(claim(j))
        data=hyp(pieces(j,x,r,w))
        end,initial,advance=split(data,3)
        limit=add(bound(j),twice(E))
        def inv(k):
            return IF(LE(k,r),Ball(b,suc(B),IF(cover(j,x,k,b),LE(mul(q,b),mul(k,limit)))))
        lb=hyp(LT(b,suc(B)))
        first=law(initial,b,lb,hyp(cover(j,x,Z,b)))
        first=right(norm(mul(q,Z),mul(Z,limit)),P.scale(q,first))
        first=intro(LE(Z,r),intro_all([(b,suc(B))],intro(cover(j,x,Z,b),first)))
        guard=hyp(LE(suc(k),r))
        lk=lt_le(at(D.gt,k),guard)
        prior=use(hyp(inv(k)),weak_lt(lk))
        after=hyp(cover(j,x,suc(k),b))
        def one(l0,ly,la,lp,f):
            old,sm,adjoin,local_step=split(f,4)
            before=law(prior,b0,l0,old)
            sa=law(premise,y,ly,a,la,sm)
            assert local_step.f==risk_data.f
            bill=cut(local_step,risk)
            excess=derive(mul(twice(suc(j)),E),times(20,mul(suc(J),E)),
                    P.scale(twice(E),small),pa(5,times(18,mul(suc(J),E))))
            ub=derive(add(a,E),twice(L),sa,excess,weak_lt(profit))
            t=add(a,E)
            sq=derive(P.square(t),P.square(twice(L)),P.scale(t,ub),P.scale(twice(L),ub))
            scaled=P.scale(twice(P.square(q)),sq)
            inside=derive(mul(T,p),mul(T,add(a,E)),bill,scaled,budget)
            paid=cancel_times(twice_pos(pb),inside)
            return derive(mul(q,b),mul(suc(k),limit),before,adjoin,paid,sa)
        inc=wrap_ex(law(advance,k,lk,b,lb,after),[b0,y,a,p],one)
        cont=intro(guard.f,intro_all([(b,suc(B))],intro(after.f,inc)))
        allrows=induction(k,inv(k),first,cont)
        result=law(allrows,r,pa(15,r),w,hyp(LT(w,suc(B))),end)
        return gens([j,x,r,w],intros([small.f,premise.f,LT(w,suc(B)),data.f],result))
    covers=union_bound()
    # Last induction on interval height.
    lx,lw,sw=map(hyp,[LT(x,K),LT(w,suc(B)),score(Z,x,w)])
    def invariant(i):return IF(LE(i,J),claim(i))
    init=law(base,x,lx,w,lw,sw)
    direct=hyp(LE(w,add(L,E)))
    yes=right(norm(add(L,E),bound(Z)),direct)
    no=absurd(use(reflect,hyp(padded)),hyp(-original),yes.f)
    first=intro(LE(Z,J),intro_all([(x,K),(w,suc(B))],intro(sw.f,cases(init,yes,no))))
    guard=hyp(LE(suc(j),J))
    low=lt_le(at(D.gt,j),guard)
    prior=use(hyp(invariant(j)),weak_lt(low))
    after=hyp(score(suc(j),x,w))
    children=law(step,j,low,x,lx,w,lw,after)
    qtimes=law(covers,j,x,q,w,weak_lt(low),prior,lw,children)
    forward=right(norm(add(bound(j),twice(E)),bound(suc(j))),cancel_times(pq,qtimes))
    clause=intro(guard.f,intro_all([(x,K),(w,suc(B))],intro(after.f,forward)))
    alllevels=induction(j,invariant(j),first,clause)
    full=use(at(alllevels,J),pa(15,J))
    def finish(lr,lw,data):
        howmany,root,children=split(data,3)
        cap=law(covers,J,K,r,w,pa(15,J),full,lw,children)
        cost=add(bound(J),twice(E))
        active=right(combine(norm(mul(times(4,O),mul(r,cost)),mul(times(4,r),cost)),
                       lift(howmany,lambda l:mul(l,cost))),P.scale(times(4,O),cap))
        qs=derive(mul(q,L),mul(q,times(20,mul(suc(J),E))),
                  active,P.scale(times(4,q),root),
                  pa(5,mul(q,mul(add(times(14,J),times(7,O)),E))))
        closed=cancel_times(pq,qs)
        return prove_by_contra(-original,profit,closed)
    collision=wrap_ex(use(last,use(fwd,total)),[r,w],finish)
    return gens(xs,intros([t.f for t in (pos,room,large,short,pe,base,step,last,total)],collision))


def main():
    name='reveals' if 'reveals' in sys.argv else 'folds'
    setup('certs/narrow/'+name+'.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    th=fold_proof(name=='reveals')
    W.finish(th)
    print(name,W.total_lines)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main()
