"""Laws of a coded doubling sequence, with all exponents inside the available tape."""
from common import *
import leanless.tiny as Y
from leanless.tiny import vs, some, every, many
from proof.library.large_normal import setup_normal
import polynomial as P


def law(p,*args):
    for a in args:
        p=use(p,a) if isinstance(a,Fact) else at(p,a)
    return p


def init(path='certs/narrow/clock.lk'):
    global h,A,U,m,Q,L,T,Z,O,G,strict,unique,up,mul_rule,derive,norm,adj
    Y.setup_tiny(path)
    Z,O=W.Z,W.O
    h,A,U,m,Q,L,T=Y.params()
    norm,adj,derive=setup_normal()
    G=generate()
    strict=increasing()
    mul_rule=product()


def read(i,z):return Y.read(T,i,z)


def ceiling(j,lj):
    return D.bounded_succ(le_le(lj,Y.ht))


def limit(i,li,x,lx,y,ly,p,q):
    return Y.same(T,Y.wt,i,ceiling(i,li),x,Y.within(lx),y,Y.within(ly),p,q)


def succ(p):return D.add_r(p,O)


def generate():
    j,y,p,q=vs(1030,4)
    def goal(i):
        return Bex(y,suc(Q),conj(read(i,y),LT(i,y),LT(Z,y)))
    def I(i):return IF(LE(i,L),goal(i))
    def initial(lg):
        return give(goal(Z),O,lg,pack(Y.tb,pa(6),pa(6)))
    # Require 1<Q so both the frame and the starting digit are large enough.
    base=intro(LE(Z,L),initial(lt_trans(hyp(LT(O,Q)),at(D.gt,Q))))
    step=hyp(LE(suc(j),L))
    lj=lt_le(at(D.gt,j),step)
    def pair0(lp,lq,g):
        t,n,e=split(g,3)
        def prev(ly,data):
            r,big,pos=split(data,3)
            eq=limit(j,weak_lt(lj),y,ly,p,lp,r,t)
            jp=H(eq,big)
            pp=H(eq,pos)
            one=use(pa(7,p),pp)
            grow=H(flip(e),lt_le(add_lt(jp,O),D.plus_l(p,one)))
            return give(goal(suc(j)),q,lq,pack(n,grow,lt_trans(at(D.zgt,j),grow)))
        return get(use(hyp(I(j)),weak_lt(lj)),y,prev)
    nxt=intro(step.f,wrap_ex(inst(Y.tick,j,lj),[p,q],pair0))
    return induction(j,I(j),base,nxt)


def take(i,li,z,fn):
    return get(law(G,i,li),z,lambda l,data:fn(l,*split(data,3)))


def doubling(i,li,x,lx,y,ly,rx,ry):
    p,q=vs(1035,2)
    def pair0(lp,lq,g):
        r,s,e=split(g,3)
        px=limit(i,weak_lt(li),p,lp,x,lx,r,rx)
        yq=limit(suc(i),D.discard(i,L,li),y,ly,q,lq,ry,s)
        return combine(yq,e,lift(px,twice))
    return wrap_ex(inst(Y.tick,i,li),[p,q],pair0)


def increasing():
    # The larger argument is the induction variable. The smaller is a free parameter.
    i,j,x,y,t=vs(1038,5)
    lx=hyp(LT(x,suc(Q)))
    rx=hyp(read(i,x))
    def I(j):
        return IF(LE(j,L),Ball(y,suc(Q),chain(read(j,y),LT(i,j),LT(x,y))))
    def close(j,p):
        return intro(LE(j,L),intro_all([(y,suc(Q))],intros([read(j,y),LT(i,j)],p)))
    base=close(Z,absurd(hyp(LT(i,Z)),pa(5,i),LT(x,y)))
    more=hyp(LE(suc(j),L))
    lj=lt_le(at(D.gt,j),more)
    ly,ry=hyp(LT(y,suc(Q))),hyp(read(suc(j),y))
    def prior(lt,r,_,pt):
        e=doubling(j,lj,t,lt,y,ly,r,ry)
        big=H(flip(e),add_pos_left(t,pt))
        less=law(hyp(I(j)),weak_lt(lj),t,lt,r,hyp(LT(i,j)))
        rt=rw(hyp(EQ(i,j)),lambda k:read(k,x),rx)
        same=limit(j,weak_lt(lj),x,lx,t,lt,rt,r)
        return cases(law(D.last,i,j,hyp(LT(i,suc(j)))),lt_trans(less,big),D.L(flip(same),big))
    nxt=close(suc(j),take(j,weak_lt(lj),t,prior))
    return gen(i,intro_all([(x,suc(Q))],intro(rx.f,induction(j,I(j),base,nxt))))


def rise(i,x,lx,rx,j,lj,y,ly,ry,ij):
    return law(strict,i,x,lx,rx,j,lj,y,ly,ry,ij)


def product():
    i,j,x,y,v,t=vs(1045,6)
    lx,ly,lv=[hyp(LT(n,suc(Q))) for n in (x,y,v)]
    rx=hyp(read(i,x))
    def premises(j):return read(j,y),read(add(i,j),v)
    def I(j):
        return IF(LE(add(i,j),L),every([(y,suc(Q)),(v,suc(Q))],
                       chain(*premises(j),EQ(mul(x,y),v))))
    def close(j,p):
        return intro(LE(add(i,j),L),intro_all([(y,suc(Q)),(v,suc(Q))],intros(premises(j),p)))
    a0,b0=map(hyp,premises(Z))
    y1=limit(Z,pa(5,L),y,ly,O,lt_trans(hyp(LT(O,Q)),at(D.gt,Q)),a0,Y.tb)
    v0=rw(pa(1,i),lambda s:read(s,v),b0)
    xv=limit(i,left(pa(1,i),hyp(LE(add(i,Z),L))),x,lx,v,lv,rx,v0)
    base=close(Z,combine(lift(y1,lambda s:mul(x,s)),pa(10,x),xv))
    grow=hyp(LE(add(i,suc(j)),L))
    high=lt_le(at(D.gt,add(i,j)),left(flip(pa(2,i,j,O)),grow))
    lj=le_lt(right(pa(3,j,i),D.in_sum(j,i)),high)
    a1,b1=map(hyp,premises(suc(j)))
    c=rw(flip(pa(2,i,j,O)),lambda s:read(s,v),b1)
    u=V(1051)
    def got(lt,rt,_,pt):
        e=doubling(j,lj,t,lt,y,ly,rt,a1)
        def second(lu,ru,__,pu):
            f=doubling(add(i,j),high,u,lu,v,lv,ru,c)
            old=law(hyp(I(j)),weak_lt(high),t,lt,u,lu,rt,ru)
            return combine(lift(e,lambda k:mul(x,k)),pa(14,x,t,t),lift(old,twice),flip(f))
        return take(add(i,j),weak_lt(high),u,second)
    step=close(suc(j),take(j,weak_lt(lj),t,got))
    return gen(i,intro_all([(x,suc(Q))],intro(rx.f,induction(j,I(j),base,step))))


def short_tick(l,ll,n,ln,rn):
    i,x,y,u,v=vs(87,3)+vs(1052,2)
    li=hyp(LT(i,l))
    def got(lu,lv,g):
        r,t,e=split(g,3)
        lo=rise(i,u,lu,r,l,ll,n,ln,rn,li)
        def less(a):
            return weak_lt(rise(suc(i),v,lv,t,l,ll,n,ln,rn,a))
        def same(a):
            return same_le(limit(l,ll,v,lv,n,ln,rw(a,lambda b:read(b,v),t),rn))
        hi=with_le(D.discard(i,l,li),less,same)
        goal=some([(x,suc(n)),(y,suc(n))],conj(read(i,x),read(suc(i),y),EQ(y,twice(x))))
        return intro_exists(goal,[(u,lt_trans(lo,at(D.gt,n))),(v,D.bounded_succ(hi))],g)
    return intro_all([(i,l)],wrap_ex(inst(Y.tick,i,lt_le(li,ll)),[u,v],got))


def main():
    init()
    W.finish(gens(Y.params(),intros([*Y.assumptions(),LT(O,Q)],pack(G,strict,mul_rule))))


if __name__=='__main__':main()
