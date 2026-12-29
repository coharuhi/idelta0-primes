"""One point of the parent-to-child alignment and the corresponding oracle bits."""
from common import *
from leanless.tiny import vs,decide,ors
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def main():
    setup('certs/narrow/lifts.lk')
    P.init()
    Z,O=W.Z,W.O
    norm,_,_=setup_normal()
    l,d,D0,x,q,r,k,u,t,v,p1,p2,b1,b2=xs=vs(2040,14)
    z,j=vs(2055,2)
    M=twice(D0)
    h=mul(d,D0)
    a=add(l,mul(d,u))
    b=add(l,mul(d,v))
    lo=add(l,mul(d,r))
    hi=add(add(l,h),mul(d,r))
    def bit(i,p):
        f=R(i,Z)
        return AND(IF(f,EQ(p,O)),IF(-f,EQ(p,Z)))
    gs=list(map(hyp,[LT(Z,D0),LT(r,D0),EQ(x,add(mul(D0,q),r)),
               LT(u,M),EQ(x,add(mul(M,k),u)),LT(v,M),EQ(add(x,D0),add(mul(M,t),v)),
               bit(a,p1),bit(b,p2),bit(lo,b1),bit(hi,b2)]))
    pd,lr,canonical,lu,first,lv,second,*bits=gs
    pm=twice_pos(pd)
    def same(i,f,g):
        def give0(flag,n):
            return trans(use(proj(f,n),flag),flip(use(proj(g,n),flag)))
        return decide(R(i,Z),lambda p:give0(p,0),lambda p:give0(p,1))
    def remainder(x,k,u,lu,ex,k1,u1,lu1,ex1):
        eq=D.compare(pm,k,k1,*D.under(M,x,pm,k,u,lu,ex),*D.under(M,x,pm,k1,u1,lu1,ex1))
        return cancel_left(combine(flip(ex),ex1,lift(flip(eq),lambda y:add(mul(M,y),u1))),u,u1)
    def aligned(rev):
        return conj(EQ(u,add(r,D0) if rev else r),EQ(v,r if rev else add(r,D0)),
                    EQ(a,hi if rev else lo),EQ(b,lo if rev else hi))
    def lift0(_,lj,div):
        def branch(eq,rev):
            up=add(r,D0)
            upper=add_lt(lr,D0)
            low=lt_trans(lr,add_pos_left(D0,pd))
            first_res,second_res=(up,r) if rev else (r,up)
            first_lim,second_lim=(upper,low) if rev else (low,upper)
            q1=suc(z) if rev else z
            parts=trans(div,lift(eq,lambda n:add(mul(twice(O),z),n)))
            unpacked=trans(canonical,lift(parts,lambda n:add(mul(D0,n),r)))
            top=trans(unpacked,norm(D.data(unpacked)[1],add(mul(M,z),first_res)))
            other=lift(unpacked,lambda n:add(n,D0))
            top2=trans(other,norm(D.data(other)[1],add(mul(M,q1),second_res)))
            e1=remainder(x,k,u,lu,first,z,first_res,first_lim,top)
            e2=remainder(add(x,D0),t,v,lv,second,q1,second_res,second_lim,top2)
            def addr(eq,goal):
                p=lift(eq,lambda s:add(l,mul(d,s)))
                return trans(p,norm(D.data(p)[1],goal))
            adr1,adr2=(hi,lo) if rev else (lo,hi)
            e3,e4=addr(e1,adr1),addr(e2,adr2)
            upper0=same(adr1,rw(e3,lambda i:bit(i,p1),bits[0]),bits[3 if rev else 2])
            lower0=same(adr2,rw(e4,lambda i:bit(i,p2),bits[1]),bits[2 if rev else 3])
            result=P.both(upper0,lower0,add)
            if rev:result=trans(result,pa(3,b2,b1))
            return pair(ors(pack(e1,e2,e3,e4),aligned(not rev),not rev),result)
        bound=D.from_succ(j,O,lj)
        return D.with_le(pa(5,j),lambda g:branch(D.anti(bound,use(pa(7,j),g)),True),
                         lambda e:branch(flip(e),False))
    result=wrap_ex(at(use(at(D.div,twice(O)),at(D.zgt,O)),q),[z,j],lift0)
    W.finish(gens(xs,intros([g.f for g in gs],result)))


if __name__=='__main__':main()
