"""Cyclic translations for intervals. Only Euclidean division and order algebra.
No binary field operations or properties of the free relation are assumed.
"""
from common import *
from leanless.tiny import vs,some,every,ors
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import amplify as amp
import sys


def code(D,q,r):return add(mul(D,q),r)


def red(d,t,r):
    q=V(2200)
    return AND(LT(r,d),Bex(q,suc(t),EQ(t,code(d,q,r))))


def row(l,d,h,t,col):
    r=V(2201)
    return Bex(r,h,AND(red(h,t,r),R(add(l,mul(d,r)),col)))


def iff(a,b):return AND(IF(a,b),IF(b,a))


def swapped(a,b,c,d):
    return OR(AND(iff(a,c),iff(b,d)),AND(iff(a,d),iff(b,c)))


def derive_all():
    Z,O=W.Z,W.O
    n,m,d,h,t,r,s,y,u,z,l,col=vs(2205,12)
    ph=hyp(LT(Z,h))
    pn=hyp(LT(Z,n))
    a,b,w,e,f=vs(2220,5)
    hr=hyp(red(h,t,r))
    norm,adj,derive=setup_normal()
    def close(xs,ps,res):return gens(xs,intros([v.f for v in ps],res))
    def write(d,pd,t,r,lr,q,eq):
        small=le_le(D.factor(pd,q),
            right(flip(eq),D.in_sum(mul(d,q),r)))
        lo=D.bounded_succ(small)
        return pair(lr,give(Bex(V(2200),suc(t),EQ(t,code(d,V(2200),r))),q,lo,eq))
    def divide(d,pd,t,r,fn):
        return wrap_ex(law(D.div,d,pd,t),[w,r],
            lambda lw,lr,eq:fn(lr,write(d,pd,t,r,lr,w,eq)))
    def uniq(d,pd,t,r,s,p1,p2):
        l1,p1=split(p1)
        l2,p2=split(p2)
        return get(p1,a,lambda _,ea:get(p2,b,lambda _,eb:
               amp.identify(d,t,pd,a,r,b,s,l1,l2,ea,eb)[1]))
    def swap_or(first,second,other,reverse):
        return ors(pair(first,second),other,not reverse)
    total=close([h,t],[ph],divide(h,ph,t,r,lambda lr,hit:
              give(Bex(r,h,red(h,t,r)),r,lr,hit)))
    hs=hyp(red(h,t,s))
    unique=close([h,t,r,s],[ph,hr,hs],uniq(h,ph,t,r,s,hr,hs))
    # Adding a period preserves and reflects a residue.
    longt=add(t,mul(h,m))
    def addperiod(r,rt):
        lr,proof=split(rt)
        def got(la,eq):
            eq0=combine(lift(eq,lambda i:add(i,mul(h,m))),
                        norm(add(code(h,a,r),mul(h,m)),code(h,add(a,m),r)))
            return write(h,ph,longt,r,lr,add(a,m),eq0)
        return get(proof,a,got)
    new=hyp(red(h,longt,r))
    def back(ls,s0):
        s1=addperiod(s,s0)
        eq=flip(law(unique,h,longt,r,s,ph,new,s1))
        return rw(eq,lambda v:red(h,t,v),s0)
    period=close([h,t,m,r],[ph],pair(intro(hr.f,addperiod(r,hr)),
                    intro(new.f,divide(h,ph,t,s,back))))
    # One period of h swaps the two lifts modulo 2h, in some order.
    pr,quot=split(hr)
    H=twice(h); H0=twice_pos(ph)
    r1=add(h,r)
    p0=lt_le(pr,D.in_sum(h,h))
    p1=D.add_l(h,pr)
    t1=add(t,h)
    def cases2(v):
        return AND(red(H,t,r1 if v else r),red(H,t1,r if v else r1))
    def half(la,eq):
        def div2(lb,le,dec):
            def variant(flag,bit):
                rep=combine(dec,lift(bit,lambda i:code(twice(O),b,i)))
                dig=O if flag else Z
                old=combine(eq,lift(rep,lambda i:code(h,i,r)))
                base=b
                lo,hi=(r1,r) if flag else (r,r1)
                new=suc(b) if flag else b
                x,y0=(p1,p0) if flag else (p0,p1)
                f0=combine(old,norm(code(h,code(twice(O),b,dig),r),code(H,b,lo)))
                f1=combine(lift(f0,lambda i:add(i,h)),norm(add(code(H,b,lo),h),code(H,new,hi)))
                return swap_or(write(H,H0,t,lo,x,base,f0),write(H,H0,t1,hi,y0,new,f1),
                       cases2(not flag),flag)
            def low(eq0):return variant(False,eq0)
            def high(pos):
                return variant(True,D.anti(D.from_succ(e,O,le),use(pa(7,e),pos)))
            return D.with_le(pa(5,e),high,lambda eq0:low(flip(eq0)))
        return wrap_ex(law(D.div,twice(O),twice_pos(pa(6)),a),[b,e],div2)
    lifts=close([h,t,r],[ph,hr],get(quot,a,half))
    # Links use equality of residues. A rotation by h on a cycle of
    # size n=2hm takes its two old labels to r and h+r in some order.
    ym=hyp(EQ(n,mul(H,m)))
    ny=hyp(red(n,t1,y))
    def periodic(v):
        first=red(H,t,r1 if v else r)
        second=red(H,y,r if v else r1)
        return AND(first,second)
    def move(flag):
        here,there=split(hyp(cases2(flag)))
        v=r if flag else r1
        def choose(lw,eq):
            eq1=combine(eq,lift(ym,lambda i:code(i,w,y)),
                       norm(code(mul(H,m),w,y),add(y,mul(H,mul(m,w)))))
            top=rw(eq1,lambda j:red(H,j,v),there)
            lower=use(proj(law(period,H,y,mul(m,w),v,H0),1),top)
            return swap_or(here,lower,periodic(not flag),flag)
        return get(proj(ny,1),w,choose)
    link=close([n,m,h,t,r,y],[ph,ym,hr,ny],
               cases(law(lifts,h,t,r,ph,hr),move(False),move(True)))
    # Reduce each test to a single oracle bit at its actual input.
    def exact_row():
        at0=hyp(row(l,d,h,t,col))
        target=R(add(l,mul(d,r)),col)
        def direction(ls,v):
            rem,yes=split(v)
            eq=flip(law(unique,h,t,r,s,ph,hr,rem))
            return rw(eq,lambda i:R(add(l,mul(d,i)),col),yes)
        one=intro(at0.f,get(at0,s,direction))
        two=intro(target,give(at0.f,r,pr,pair(hr,hyp(target))))
        return close([d,h,l,t,col,r],[ph,hr],pair(one,two))
    exact=exact_row()
    def iff_join(prev,next):
        left,right=split(prev)
        after,before=split(next)
        _,a0,_=W.expr[left.f]
        _,a1,_=W.expr[after.f]
        return pair(intro(-a0,use(before,use(left,hyp(-a0)))),
                    intro(-a1,use(right,use(after,hyp(-a1)))))
    def join_single(flag):
        rem0,rem1=split(hyp(cases2(flag)))
        def bind(value,hit,right_half):
            l1=add(l,mul(d,h)) if right_half else l
            v=r1 if right_half else r
            actual=law(exact,d,H,l,value,col,v,H0,hit)
            same=norm(add(l,mul(d,v)),add(l1,mul(d,r)))
            fixed=rw(same,lambda i:iff(row(l,d,H,value,col),R(i,col)),actual)
            return iff_join(fixed,law(exact,d,h,l1,t,col,r,ph,hr))
        a0=bind(t,rem0,flag)
        a1=bind(t1,rem1,not flag)
        A,B=row(l,d,H,t,col),row(l,d,H,t1,col)
        C,D0=row(l,d,h,t,col),row(add(l,mul(d,h)),d,h,t,col)
        other=AND(iff(A,C),iff(B,D0)) if flag else AND(iff(A,D0),iff(B,C))
        return swap_or(a0,a1,other,flag)
    joinp=cases(law(lifts,h,t,r,ph,hr),join_single(False),join_single(True))
    join=close([l,d,h,t,col],[ph],get(law(total,h,t,ph),r,lambda _,rem:cut(rem,joinp)))
    # A shift folded back into [n] gives precisely the same row at every z.
    un=hyp(EQ(n,mul(h,m)))
    yt=hyp(red(n,t,y))
    def position(lr,rem):
        def reduce(lw,eq):
            uv=combine(lift(eq,lambda j:add(z,j)),lift(un,lambda i:add(z,code(i,w,y))),
               norm(add(z,code(mul(h,m),w,y)),add(add(z,y),mul(h,mul(m,w)))))
            long0=use(proj(law(period,h,add(z,y),mul(m,w),r,ph),0),rem)
            used=rw(flip(uv),lambda j:red(h,j,r),long0)
            return iff_join(law(exact,d,h,l,add(z,t),col,r,ph,used),
                    law(exact,d,h,l,add(z,y),col,r,ph,rem))
        return get(proj(yt,1),w,reduce)
    position0=close([n,m,l,d,h,z,t,y,col],[ph,un,yt],
                 get(law(total,h,add(z,y),ph),r,position))
    return pack(total,unique,period,lifts,link,exact,join,position0)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    setup('certs/narrow/cyclic.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    th=derive_all()
    W.finish(th)
    print('cyclic',W.total_lines)
