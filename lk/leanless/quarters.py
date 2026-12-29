"""One bounded induction for the uniform-width target argument.
The score and its local estimates are explicit hypotheses, never new rules.
"""
from common import *
from leanless.tiny import vs,some,every,many
from leanless.clock import law
from leanless.padding import shape,copy_rows,prove
from proof.library.large_normal import setup_normal
import polynomial as P
import amplify as amp
import sys


def times(n,t):
    if n==1:return t
    if n%2==0:return twice(times(n//2,t))
    return add(t,times(n-1,t))


def cube(t):return mul(t,mul(t,t))


def scalar(q,J,E,L,B,large,short,pe):
    norm,adj,derive=setup_normal()
    Z,O=W.Z,W.O
    # 8 <= q gives (6J+14) E < L when J <= q.
    pq=lt_le(pa(6),le_le(D.in_sum(O,O),le_le(D.in_sum(twice(O),twice(O)),le_le(
        D.in_sum(times(4,O),times(4,O)),large))))
    one=use(pa(7,q),pq)
    def sq(le):
        y,x=D.data(le)
        return derive(mul(x,x),mul(y,y),P.scale(x,le),P.scale(y,le))
    square=sq(large)
    forty=times(40,O)
    gap=times(24,O)
    positive=pa(6)
    for i in range(4):positive=twice_pos(positive)
    gap_pos=lt_le(positive,right(norm(add(times(16,O),times(8,O)),gap),D.in_sum(times(16,O),times(8,O))))
    sixtyfour=P.square(times(8,O))
    bound=D.H(norm(add(forty,gap),sixtyfour),add_pos_left(forty,gap_pos))
    low=D.mul_lt(lt_le(bound,square),pq)
    lhs=times(20,mul(suc(J),E))
    base=derive(lhs,mul(mul(forty,q),E),
        P.scale(times(20,E),short),P.scale(times(20,E),one))
    profit=le_lt(base,D.H(norm(mul(mul(P.square(q),q),E),L),D.mul_lt(low,pe)))
    # An upper bound for the one-step error across all levels.
    budget=derive(mul(times(8,P.square(q)),P.square(L)),mul(B,E),P.scale(mul(P.square(q),P.square(L)),large))
    return profit,budget


def prove_quarters():
    Z,O=W.Z,W.O
    n,h,q,J,K,E=xs=vs(1950,6)
    m,u,v=shape(n,h)
    g=copy_rows(n,h)
    pos,room,large,short,pe=map(hyp,[LT(Z,n),LE(n,h),LE(times(8,O),q),LE(J,q),LT(Z,E)])
    fwd,_,_,reflect=split(prove(n,h,pos,room),4)
    q3=cube(q)
    L=mul(q3,E)
    B=mul(P.square(q3),L)
    def posprod(px,py):return D.L(pa(9,D.data(px)[1]),D.mul_l(px,py))
    pq=lt_le(twice_pos(twice_pos(twice_pos(pa(6)))),large)
    p3=posprod(pq,posprod(pq,pq))
    pl=posprod(p3,pe)
    pb=posprod(posprod(p3,p3),pl)
    profit,budget=scalar(q,J,E,L,B,large,short,pe)
    norm,adj,derive=setup_normal()
    j,x,w,y,a,p=vs(1980,6)
    def score(i,x,t):return R(x,add(n,add(mul(i,suc(B)),t)))
    def bound(i):return add(L,mul(suc(twice(i)),E))
    def toll(a,p):
        bill=twice(mul(P.square(q),P.square(add(a,E))))
        return LE(twice(mul(B,p)),add(twice(mul(B,a)),add(bill,mul(B,E))))
    def step_content(i,last=False):
        cap=LE(times(4,L),add(times(3,p),times(8,E))) if last else LE(w,add(p,E))
        return some([(y,K),(a,suc(B)),(p,suc(mul(q,B)))],conj(score(i,y,a),toll(a,p),cap))
    X=[(x,K),(w,suc(B))]
    original=amp.collision(m,n)
    padded=amp.collision(u,v,g)
    base=hyp(every(X,IF(score(Z,x,w),OR(LE(w,add(L,E)),padded))))
    step=hyp(every([(j,J),*X],IF(score(suc(j),x,w),step_content(j))))
    last=hyp(IF(amp.total(u,v,g),step_content(J,True)))
    total=hyp(amp.total(m,n))
    lx,lw,sw=map(hyp,[LT(x,K),LT(w,suc(B)),score(Z,x,w)])
    def claim(i):return every(X,IF(score(i,x,w),LE(w,bound(i))))
    def invariant(i):return IF(LE(i,J),claim(i))
    init=law(base,x,lx,w,lw,sw)
    direct=hyp(LE(w,add(L,E)))
    yes=right(norm(add(L,E),bound(Z)),direct)
    no=absurd(use(reflect,hyp(padded)),hyp(-original),yes.f)
    first=intro(LE(Z,J),intro_all(X,intro(sw.f,cases(init,yes,no))))
    # Arithmetic closure of a projection. p is q times an unprojected score.
    def project(i,hi,sa,risk):
        # a+E <= 2L
        excess=derive(mul(twice(suc(i)),E),times(20,mul(suc(J),E)),
                P.scale(twice(E),hi),pa(5,times(18,mul(suc(J),E))))
        ub=derive(add(a,E),twice(L),sa,excess,weak_lt(profit))
        t=add(a,E)
        small=derive(P.square(t),P.square(twice(L)),P.scale(t,ub),P.scale(twice(L),ub))
        scaled=P.scale(twice(P.square(q)),small)
        inside=derive(mul(twice(B),p),mul(twice(B),add(a,E)),risk,scaled,budget)
        return cancel_times(twice_pos(pb),inside)
    guard=hyp(LE(suc(j),J))
    low=lt_le(at(D.gt,j),guard)
    prior=use(hyp(invariant(j)),weak_lt(low))
    after=hyp(score(suc(j),x,w))
    def advance(ly,la,lp,data):
        sy,risk,cap=split(data,3)
        score0=law(prior,y,ly,a,la,sy)
        paid=project(j,weak_lt(low),score0,risk)
        return derive(w,bound(suc(j)),cap,paid,score0)
    forward=wrap_ex(law(step,j,low,x,lx,w,lw,after),[y,a,p],advance)
    clause=intro(guard.f,intro_all(X,intro(after.f,forward)))
    alllevels=induction(j,invariant(j),first,clause)
    full=use(at(alllevels,J),pa(15,J))
    def finish(ly,la,lp,data):
        sy,risk,cap=split(data,3)
        sa=law(full,y,ly,a,la,sy)
        paid=project(J,pa(15,J),sa,risk)
        finalbound=derive(L,times(20,mul(suc(J),E)),cap,
              P.scale(times(3,O),paid),P.scale(times(3,O),sa),
              pa(5,mul(add(times(14,J),times(6,O)),E)))
        return prove_by_contra(-original,profit,finalbound)
    collision=wrap_ex(use(last,use(fwd,total)),[y,a,p],finish)
    return gens(xs,intros([t.f for t in (pos,room,large,short,pe,base,step,last,total)],collision))


def main():
    setup('certs/narrow/quarters.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    th=prove_quarters()
    W.finish(th)
    print('quarters',W.total_lines)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main()
