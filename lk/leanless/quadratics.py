"""Small-design theorem for the proposed single generator. Integer quadratics.
The proof of overlap needs only ordered semiring arithmetic with differences."""
from common import *
from leanless.scale import mul_le
from leanless.tiny import vs
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def prove():
    import base as f
    Z,O=W.Z,W.O
    B,w,x,y,z,X,Y,F,a,b,c,d,e,g=vs(2370,14)
    def val(t,row):
        a,b,c=row
        return add(a,mul(t,add(b,mul(t,c))))
    u,v=(a,b,c),(d,e,g)
    def agree(i):return EQ(val(i,u),val(i,v))
    def elim(s,t,U,V,lt,eq):
        # tU+sV=tV+sU and s<t.
        def got(delta,_,L):
            def positive(no):
                zero=D.anti(no,pa(5,delta))
                same=combine(L,lift(zero,lambda z:add(s,z)),pa(1,s))
                return prove_by_contra(no.f,D.H(same,lt),pa(15,s))
            pos=positive(hyp(LE(delta,Z)))
            left0=lift(L,lambda k:add(mul(k,U),mul(s,V)))
            right0=lift(L,lambda k:add(mul(k,V),mul(s,U)))
            test=f.balance(mul(delta,U),mul(delta,V),combine(flip(left0),eq,right0))
            return D.anti(cancel_times(pos,same_le(test)),cancel_times(pos,same_le(flip(test))))
        return f.gap_value(weak_lt(lt),got)
    h,k=map(hyp,[LT(x,y),LT(y,z)])
    r,s,t=map(hyp,[agree(j) for j in (x,y,z)])
    def slope(t,b,c):return add(b,mul(add(x,t),c))
    def secant(t,lt,at):
        U,V=slope(t,b,c),slope(t,e,g)
        identity=f.balance(add(mul(t,U),mul(x,V)),add(mul(t,V),mul(x,U)),at,flip(r))
        return elim(x,t,U,V,lt,identity)
    sy=secant(y,h,s)
    sz=secant(z,lt_trans(h,k),t)
    compare=f.balance(add(mul(z,c),mul(y,g)),add(mul(z,g),mul(y,c)),sz,flip(sy))
    ceq=elim(y,z,c,g,k,compare)
    beq=f.balance(b,e,sy,lift(flip(ceq),lambda i:mul(add(x,y),i)))
    aeq=f.balance(a,d,r,lift(flip(beq),lambda i:mul(x,i)),lift(flip(ceq),lambda i:mul(x,mul(x,i))))
    pattern=f.close([x,y,z,*u,*v],[h,k,r,s,t],pack(aeq,beq,ceq))
    len0=mul(B,mul(w,w))
    def ix(i,q):return add(mul(len0,i),val(i,q))
    small=hyp(LT(x,w))
    ba,bb,bc=hs=[hyp(LT(i,B)) for i in u]
    # f(x)<B(1+x+x^2)<=B w^2.
    norm,adjust,derive=setup_normal()
    size0=derive(suc(val(x,u)),mul(B,mul(suc(x),suc(x))),f.disc(ba),P.scale(x,weak_lt(bb)),
                   P.scale(mul(x,x),weak_lt(bc)),pa(5,mul(B,x)))
    cap0=le_le(size0,P.scale(B,mul_le(f.disc(small),f.disc(small))))
    bound=f.last_strict(cap0)
    cap1=derive(suc(ix(x,u)),mul(len0,w),cap0,P.scale(len0,f.disc(small)))
    size=f.close([B,w,x,*u],[small,*hs],pair(bound,f.last_strict(cap1)))
    # The first coordinate is the quotient of the single numerical address.
    ha,hb,hit=map(hyp,[LT(a,B),LT(b,B),EQ(add(mul(B,x),a),add(mul(B,y),b))])
    def side(x,y,a,b,h,e):
        n=hyp(LT(x,y))
        top=derive(suc(add(mul(B,x),a)),add(mul(B,y),b),P.scale(B,f.disc(n)),f.disc(h),pa(5,b))
        return prove_by_contra(n.f,D.H(flip(e),f.last_strict(top)),pa(15,add(mul(B,x),a)))
    xy=D.anti(side(y,x,b,a,hb,flip(hit)),side(x,y,a,b,ha,hit))
    ab=cancel_left(combine(flip(lift(xy,lambda t:add(mul(B,t),a))),hit),a,b)
    digit=f.close([B,x,y,a,b],[ha,hb,hit],pair(xy,ab))
    l0,r0,a0,b0=vs(2390,4)
    digit_use=gens([B,l0,r0,a0,b0],at(digit,B,l0,r0,a0,b0))
    # Three distinct common addresses force equality of rows.
    lefts=[x,y,z]
    rights=[X,Y,F]
    ga=[hyp(LT(i,B)) for i in (*u,*v)]
    bounds=[hyp(LT(i,w)) for i in lefts+rights]
    hits=[hyp(EQ(ix(i,u),ix(j,v))) for i,j in zip(lefts,rights)]
    def lift_agreement(i,j,li,lj,eq):
        L=proj(f.law(size,B,w,i,*u,li,*ga[:3]),0)
        R0=proj(f.law(size,B,w,j,*v,lj,*ga[3:]),0)
        same,agree=split(f.law(digit_use,len0,i,j,val(i,u),val(j,v),L,R0,eq))
        return trans(agree,lift(flip(same),lambda t:val(t,v)))
    agree0=[lift_agreement(*args) for args in zip(lefts,rights,bounds[:3],bounds[3:],hits)]
    out=f.law(pattern,x,y,z,*u,*v,h,k,*agree0)
    final=f.close([B,w,*lefts,*rights,*u,*v],[*ga,*bounds,h,k,*hits],out)
    return pack(pattern,size,digit,final)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    W.run('certs/narrow/quadratics.lk')
    D.Z,D.O=W.Z,W.O
    D.pred,D.last,D.gt,D.zgt=basics()
    x,y=V(78),V(79)
    D.DISC=gens([x,y],intro(LT(x,y),gap(x,y,hyp(LT(x,y)))))
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    th=prove()
    W.finish(th)
    print('quadratics',W.total_lines,len(W.expr),flush=True)
