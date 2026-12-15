"""Monotonicity and two-sided product estimates from the binary recurrence alone.

R is temporary notation for the graph of floor(log2). The assembly replaces it
everywhere with the arithmetic formula in the two primitive log certificates.
"""
from base import *
def log_axioms():
    x,k,j=vv(1310,3)
    total=A(x,IF(positive(x),Bex(k,x,AND(R(x,k),A(j,IF(R(x,j),EQ(j,k)))))))
    x,k=vv(1440,2)
    rules=AND(R(O,Z),All([x,k],IF(R(x,k),AND(R(twice(x),suc(k)),R(suc(twice(x)),suc(k))))))
    return total,rules
def log_of(x,px,fn):
    j=fresh()
    return get(law(total,x,px),j,lambda lj,data:fn(j,lj,proj(data,0)))
def same_log(x,px,h,g):
    _,k=D.data(h)
    _,l=D.data(g)
    def answer(_,data):
        unique=proj(data,1)
        return trans(law(unique,k,h),flip(law(unique,l,g)))
    return get(law(total,x,px),fresh(),answer)
def log_bound(x,px,h):
    return log_of(x,px,lambda j,lj,g:L(same_log(x,px,g,h),lj))
def halve(x,big,h,fn):
    # For 1<x and log x=k supply u,m with 0<u, 2u<=x<2u+2 and k=m+1.
    def rem(u,r,lu,lr,e):
        low,high=D.under(two,x,twice_pos(pa(6)),u,r,lr,e)
        low=left(norm(mul(two,u),twice(u)),low)
        high=right(norm(mul(two,suc(u)),suc(suc(twice(u)))),disc(high))
        top=last_strict(high)
        pu=prove_by_contra(LE(u,Z),big,derive(x,O,last(top),hyp(LE(u,Z)),hyp(LE(u,Z))))
        small=lt_le(add_pos_left(u,pu),low)
        def read(m,lm,hm):
            def result(odd,er):
                w=suc(twice(u)) if odd else twice(u)
                eq=combine(e,lift(flip(er),lambda z:add(mul(two,u),z)),norm(add(mul(two,u),O if odd else Z),w))
                value=rw(flip(eq),lambda z:R(z,suc(m)),proj(law(step,u,m,hm),int(odd)))
                return same_log(x,lt_trans(pa(6),big),h,value)
            shift=caseZero(r,lambda er:result(False,er),lambda pr:result(True,D.anti(le1(pr),last(lr))))
            return fn(u,m,pu,small,lm,hm,shift,low,last(top))
        return log_of(u,pu,read)
    return divide(x,two,twice_pos(pa(6)),rem)

def induction_log(product):
    # In product mode, y*x <= z < (y+1)*x. After halving y,z the
    # same relation holds. The only other case needed is y <= z.
    x,i,y,z,M,k,j=variables(7)
    px,xi=yes(x),hyp(R(x,i))
    def hs(y):
        return [positive(y),R(y,k),positive(z),R(z,j)]+(
            [LE(mul(y,x),z),LT(z,mul(suc(y),x))] if product else [LE(y,z)])
    end=AND(LE(add(k,i),j),LE(j,suc(add(k,i)))) if product else LE(k,j)
    def box(y):return [(z,suc(M)),(k,y),(j,z)]
    def prop(y):
        out=chain(*hs(y),end)
        for a,b in reversed(box(y)):out=Ball(a,b,out)
        return out
    def proof(ih):
        py,yk,pz,zj,lo,*extra=map(hyp,hs(y))
        lz=hyp(LT(z,suc(M)))
        def base(e):
            kz=same_log(y,py,yk,rw(e,lambda t:R(t,Z),zero))
            if not product:return left(flip(kz),pa(5,j))
            lower=left(combine(lift(flip(e),lambda t:mul(t,x)),one_l(x)),lo)
            upper=le_le(weak_lt(extra[0]),same_le(combine(lift(flip(e),lambda t:mul(suc(t),x)),norm(mul(two,x),twice(x)))))
            low0=monotone(px,pz,xi,zj,lower)
            high0=monotone(pz,twice_pos(px),zj,proj(law(step,x,i,xi),0),upper)
            ek=combine(lift(kz,lambda t:add(t,i)),norm(add(Z,i),i))
            return pair(left(flip(ek),low0),right(lift(flip(ek),suc),high0))
        def larger(big):
            yz=le_le(right(pa(12,x,y),D.factor(px,y)),lo) if product else lo
            def first(u,m,pu,small,lm,um,ek,yl,yh):
                def second(v,n,pv,smaller,ln,vn,ej,zl,zh):
                    core=law(ih(u,small),v,lt_trans(smaller,lz),m,lm,n,ln,pu,um,pv,vn)
                    def half_le(a,l):
                        bad=hyp(LT(v,a))
                        too_high=derive(suc(z),z,l,disc(bad),disc(bad),zh)
                        return prove_by_contra(bad.f,succ_lt(z),too_high)
                    if product:
                        low=half_le(mul(u,x),le_le(D.times_r(yl,px),lo))
                        bad=hyp(LE(mul(suc(u),x),v))
                        up=derive(mul(suc(y),x),z,D.times_r(yh,px),bad,bad,zl)
                        high=prove_by_contra(bad.f,extra[0],up)
                        a,b=split(apply(core,low,high))
                        e=combine(lift(ek,lambda t:add(t,i)),norm(add(suc(m),i),suc(add(m,i))))
                        return pair(right(flip(ej),left(flip(e),inc(a))),left(flip(ej),right(lift(flip(e),suc),inc(b))))
                    earlier=use(core,half_le(u,le_le(yl,lo)))
                    return right(flip(ej),left(flip(ek),inc(earlier)))
                return halve(z,lt_le(big,yz),zj,second)
            return halve(y,big,yk,first)
        return intro_all(box(y),intros(hs(y),with_le(le1(py),larger,base)))
    proved=strong(y,prop,proof)
    y,z,k,j=variables(4)
    if product:
        t=mul(y,x)
        py,yk,th=yes(y),hyp(R(y,k)),hyp(R(t,j))
        top=H(norm(add(t,x),mul(suc(y),x)),add_pos_left(t,px))
        pr=law(at(gen(M,proved),t),y,t,succ_lt(t),k,log_bound(y,py,yk),j,log_bound(t,prod(py,px),th),
               py,yk,prod(py,px),th,same(t),top)
        return close([y,x,k,i,j],[py,px,yk,xi,th],pr)
    py,yk,pz,zj,lo=map(hyp,hs(y))
    ans=law(at(gen(M,proved),z),y,z,succ_lt(z),k,log_bound(y,py,yk),j,log_bound(z,pz,zj),py,yk,pz,zj,lo)
    return close([y,z,k,j],[py,pz,yk,zj,lo],ans)

def monotone(px,py,lx,ly,le):
    x,i=D.data(lx)
    y,j=D.data(ly)
    return law(mono,x,y,i,j,px,py,lx,ly,le)
def product_bounds(px,py,lx,ly,logprod):
    x,i=D.data(lx)
    y,j=D.data(ly)
    return split(law(product_log,x,y,i,j,D.data(logprod)[1],px,py,lx,ly,logprod))
def log_pos(high,logx):
    low=proj(law(step,O,Z,zero),0)
    upper=monotone(twice_pos(pa(6)),lt_trans(pa(6),high),low,logx,disc(high))
    return lt_le(at(D.zgt,Z),upper)
def setup_lengths():
    global mono,product_log,total,recurrence,zero,step
    total,recurrence=map(hyp,log_axioms())
    zero,step=split(recurrence)
    mono=induction_log(False)
    product_log=induction_log(True)
    return checkpoint('binary log product',intros(log_axioms(),pair(mono,product_log)))

