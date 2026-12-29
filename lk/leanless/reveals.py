"""Close the pair estimate from local comparisons at each revealed bit and
a tree with cancelling leaf values. The field-specific realization remains open.
"""
from common import *
from leanless.tiny import vs,every,some
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import amplify as amp


def build(n,q,B,E,C):
    Z,O=W.Z,W.O
    Q=P.square(q)
    M=suc(P.square(P.square(B)))
    small=P.square(E)
    delta=mul(Q,small)
    err=mul(P.square(mul(q,P.square(q))),small)
    three=add(O,twice(O))
    four=twice(twice(O))
    i,k,w,v,x,y,a,b,c,d,p,z,end,X,Y=vs(2070,15)
    A,U,V,t,t0=vs(2090,5)
    Xs=[(x,M),(y,M)]
    def key(address,i,w):return R(address,add(add(n,C),amp.code(M,i,w)))
    def leaf(address,i,k,x,y):
        pre=amp.code(suc(Q),i,k)
        offset=add(add(n,C),mul(suc(Q),M))
        return R(address,add(offset,amp.code(M,amp.code(M,pre,x),y)))
    def cancels(address,i,X,Y):
        def node(k,x,y):return leaf(address,i,k,x,y)
        kids=some([(a,M),(b,M),(c,M),(d,M)],conj(node(k,a,b),node(k,c,d),
                  LE(twice(x),add(add(a,c),small)),LE(add(b,d),add(twice(y),small))))
        return conj(node(Q,X,Y),every(Xs,IF(node(Z,x,y),LE(x,y))),
               every([(k,Q),*Xs],IF(node(suc(k),x,y),kids)))
    def transition(address):
        return some([(v,M),(p,M),(z,M),(X,M),(Y,M)],
           conj(key(address,i,v),LE(w,add(v,add(p,delta))),
                LE(twice(p),add(mul(three,delta),z)),
                LE(add(mul(four,z),Y),add(mul(three,delta),X)),
                cancels(address,i,X,Y)))
    def data(address,t,t0,U,V):
        start=Ball(w,M,IF(key(address,Z,w),LE(w,add(twice(mul(U,V)),delta))))
        step=every([(i,Q),(w,M)],IF(key(address,suc(i),w),transition(address)))
        done=Bex(end,M,AND(key(address,Q,end),LE(t,add(t0,add(end,delta)))))
        return conj(start,step,done)
    norm,adj,derive=setup_normal()
    # Subinduction on the remaining height of a cancellation comparison.
    limits=[hyp(LT(x,M)),hyp(LT(y,M))]
    def cancel():
        given=hyp(cancels(A,i,X,Y))
        top,start,step=split(given,3)
        def node(k):return leaf(A,i,k,x,y)
        def radius(k):return add(y,mul(k,small))
        def inv(k):return IF(LE(k,Q),every(Xs,IF(node(k),LE(x,radius(k)))))
        lx,ly=limits
        low=law(start,x,lx,y,ly,hyp(node(Z)))
        init=intro(LE(Z,Q),intro_all(Xs,intro(node(Z),right(norm(y,radius(Z)),low))))
        after=hyp(node(suc(k)))
        room=hyp(LE(suc(k),Q))
        lk=lt_le(at(D.gt,k),room)
        ih=use(hyp(inv(k)),weak_lt(lk))
        def children(la,lb,lc,ld,f):
            l,r,g,h=split(f,4)
            L0=law(ih,a,la,b,lb,l)
            R0=law(ih,c,lc,d,ld,r)
            inc=derive(mul(twice(O),x),mul(twice(O),radius(suc(k))),g,h,L0,R0)
            return cancel_times(twice_pos(pa(6)),inc)
        done=wrap_ex(law(step,k,lk,x,lx,y,ly,after),[a,b,c,d],children)
        cont=intro(room.f,intro_all(Xs,intro(after.f,done)))
        lx0,ly0=map(hyp,[LT(X,M),LT(Y,M)])
        out=law(induction(k,inv(k),init,cont),Q,pa(15,Q),X,lx0,Y,ly0,top)
        return intros([lx0.f,ly0.f,given.f],out)
    cut0=cancel()
    # Second induction over all reveal positions, padded up to q^2.
    given=hyp(data(A,t,t0,U,V))
    start,step,last=split(given,3)
    def val(i):return key(A,i,w)
    def cap(i):return add(twice(mul(U,V)),add(delta,mul(i,mul(three,delta))))
    def inv(i):return IF(LE(i,Q),Ball(w,M,IF(val(i),LE(w,cap(i)))))
    lw=hyp(LT(w,M))
    low=law(start,w,lw,hyp(val(Z)))
    low=right(norm(add(twice(mul(U,V)),delta),cap(Z)),low)
    init=intro(LE(Z,Q),intro_all([(w,M)],intro(val(Z),low)))
    after=hyp(val(suc(i)))
    room=hyp(LE(suc(i),Q))
    li=lt_le(at(D.gt,i),room)
    ih=use(hyp(inv(i)),weak_lt(li))
    def advance(lv,lp,lz,lX,lY,f):
        old,change,square,diagonal,tree=split(f,5)
        off=apply(cut0,lX,lY,tree)
        smallz=cancel_times(twice_pos(twice_pos(pa(6))),derive(mul(four,z),mul(four,delta),diagonal,off))
        limit=cancel_times(twice_pos(pa(6)),derive(mul(twice(O),p),mul(twice(O),twice(delta)),square,smallz))
        prior=law(ih,v,lv,old)
        return derive(w,cap(suc(i)),change,limit,prior)
    inc=wrap_ex(law(step,i,li,w,lw,after),[v,p,z,X,Y],advance)
    clause=intro(room.f,intro_all([(w,M)],intro(after.f,inc)))
    final=law(induction(i,inv(i),init,clause),Q,pa(15,Q))
    large=hyp(LE(twice(four),q))
    pq=lt_le(twice_pos(twice_pos(twice_pos(pa(6)))),large)
    one=use(pa(7,q),pq)
    five=derive(add(three,twice(O)),Q,pa(5,three),large,D.factor(pq,q))
    def close(le,pair0):
        top,h=split(pair0)
        final0=law(final,end,le,top)
        return derive(t,add(t0,add(twice(mul(U,V)),err)),h,final0,
                   P.scale(twice(delta),le_le(one,D.factor(pq,q))),P.scale(mul(Q,delta),five))
    proved=get(last,end,close)
    bound=gens([A,t,t0,U,V],intro(given.f,proved))
    return data,bound,large
