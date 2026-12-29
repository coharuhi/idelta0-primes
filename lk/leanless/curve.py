"""A dyadically scaled, piecewise quadratic bound on a binary prediction game."""
from common import *
from proof.library.large_normal import setup_normal
import polynomial as P
from pathlib import Path


def sq(t):return mul(t,t)
def F(B,t):return add(twice(sq(B)),sq(add(B,t)))


def combine_cases(b,v,l,r):
    # Betting step. The width at index u B + v is 2^u F(B,v).
    O=W.O
    s=suc(b)
    B=twice(sq(s))
    a=suc(s)
    c=add(B,v)
    u=F(B,v)
    _,_,derive=setup_normal()
    def left0():
        e=hyp(EQ(add(l,a),v))
        # F(l) + 2a(B+v) = F(v) + a^2
        h=lift(e,lambda t:sq(add(B,t)))
        k=lift(flip(e),lambda t:twice(mul(a,add(B,t))))
        return e,twice(F(B,l)),derive(add(F(B,l),twice(mul(a,c))),add(u,sq(a)),
                                      same_le(h),same_le(k))
    def left1():
        e=hyp(EQ(add(l,a),c))
        h=lift(e,lambda t:sq(add(B,t)))
        k=lift(flip(e),lambda t:twice(mul(a,add(B,t))))
        return e,F(B,l),derive(add(F(B,l),twice(twice(mul(a,c)))),twice(add(u,sq(a))),
                           same_le(h),same_le(k),P.nonnegative(v,a))
    def right0():
        e=hyp(EQ(r,add(v,b)))
        h=lift(e,lambda t:sq(add(B,t)))
        return [e],twice(F(B,r)),derive(F(B,r),add(u,add(twice(mul(b,c)),twice(sq(b)))),
                                           same_le(h),pa(5,sq(b)))
    def right1():
        e=hyp(EQ(add(B,r),add(v,b)))
        h=lift(e,lambda t:sq(add(B,t)))
        small=hyp(LE(r,b))
        rr=le_le(P.scale(r,small),left(pa(12,b,r),P.scale(b,small)))
        return [e,small],twice(twice(F(B,r))),derive(twice(F(B,r)),
                         add(u,add(twice(mul(b,c)),twice(sq(b)))),same_le(h),rr)
    def join(left0,right0,low,high):
        e,x,px=left0
        hs,y,py=right0
        # 2a^2 + 4b^2 <= 8(B+v), since B = 2(b+1)^2.
        spare=add(add(mul(twice(sq(b)),suc(twice(twice(O)))),mul(twice(twice(twice(b))),suc(twice(O)))),
                      twice(twice(twice(add(v,O)))))
        th=derive(add(x,y),twice(twice(u)),*([px]*(1 if low else 2)),py,py,pa(5,spare))
        return intros([e.f,*[h.f for h in hs]],th)
    regular=left0()
    plain=right0()
    return pack(join(regular,plain,False,False),join(left1(),plain,True,False),join(regular,right1(),False,True))


def main():
    out=Path('certs/narrow/curve.lk')
    setup(str(out))
    P.init()
    xs=list(map(V,range(190,194)))
    W.finish(gens(xs,combine_cases(*xs)))


if __name__=='__main__':main()
