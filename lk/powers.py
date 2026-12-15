"""Arithmetic of powers using a formula about prime divisors only."""
from divisors import *

def pure(p,u):
    r=V(3321)
    return AND(positive(u),Ball(r,suc(u),chain(prime(r),dvd(r,u),EQ(r,p))))
def pure_one(p):
    r=V(3321)
    lr,h,d=map(hyp,[LT(r,suc(O)),prime(r),dvd(r,O)])
    bad=absurd(proj(h,0),last(lr),EQ(r,p))
    return pair(pa(6),intro_all([(r,suc(O))],intros([h.f,d.f],bad)))
def identifies(h,hr,dr):
    r=D.data(proj(hr,0))[1]
    return law(proj(h,1),r,under(le_div(proj(h,0),dr)),hr,dr)
def pure_factor(p,u,v,h,d):
    r=V(3321)
    lr,hr,dr=map(hyp,[LT(r,suc(v)),prime(r),dvd(r,v)])
    match=identifies(h,hr,dtrans(r,v,u,dr,d))
    return pair(pos_div(proj(h,0),d),intro_all([(r,suc(v))],intros([hr.f,dr.f],match)))
def product_cases(r,x,y,hr,div,left0,right0):
    return decide(dvd(r,y),right0,lambda ny:left0(law(euclid,r,x,y,hr,div,ny)))
def step_proof():
    p,u=variables(2)
    hp,hu=map(hyp,[prime(p),pure(p,u)])
    r=V(3321)
    hr,dr=map(hyp,[prime(r),dvd(r,mul(p,u))])
    def first(d):
        parts=law(proj(hp,1),r,under(le_div(pp(hp),d)),d)
        def impossible(e):
            return reject(H(e,proj(hr,0)),EQ(r,p))
        return either(parts,impossible,lambda e:e)
    result=product_cases(r,p,u,hr,dr,first,lambda d:identifies(hu,hr,d))
    return close([p,u],[hp,hu],pair(prod(pp(hp),proj(hu,0)),intro_all([(r,suc(mul(p,u)))],intros([hr.f,dr.f],result))))
def pure_dvd(p,u,hu,high):
    def hit(r,lr,body):
        hr,dr=split(body)
        return rw(identifies(hu,hr,dr),lambda a:dvd(a,u),dr)
    return many_get(law(exists_prime,u,high),1,hit)
def peel(p,u,hu,high,fn):
    def got(v,_,eq):
        pos,pv,lp,lv=factor_bounds(proj(hu,0),eq)
        hv=pure_factor(p,u,v,hu,rw(flip(eq),lambda z:dvd(v,z),div_other(p,v)))
        return fn(v,eq,hv,lv)
    return read_div(pure_dvd(p,u,hu,high),got)
def cancel_div(p,u,v,pos,d):
    def raw(w,_,e):
        same0=trans(e,pa(11,p,u,w))
        eq=D.anti(cancel_times(pos,same_le(same0)),cancel_times(pos,same_le(flip(same0))))
        return multiple(u,w,v,eq)
    return read_div(d,raw)
def induction_case(p,u,hp,hu,high,fn):
    def earlier(v,e,hv,lv):
        lower=H(flip(e),L(one_l(v),D.mul_lt(proj(hp,0),proj(hv,0))))
        return fn(v,e,hv,lower)
    return peel(p,u,hu,high,earlier)

def chain_proof():
    p,u,v,w=variables(4)
    hp,hu,hw,le,lw=map(hyp,[prime(p),pure(p,u),pure(p,w),LE(u,w),LT(w,suc(v))])
    def prop(z):
        return IF(pure(p,z),Ball(w,suc(v),chain(pure(p,w),LE(z,w),dvd(z,w))))
    def step(ih):
        def high(big):
            def lower(s,es,hs,ls):
                def other(t,et,ht,lt):
                    ratio=cancel_times(pp(hp),right(et,left(es,le)))
                    div=law(ih(s,ls),hs,t,le_lt(lt,lw),ht,ratio)
                    return rw(flip(et),lambda z:dvd(u,z),rw(flip(es),lambda z:dvd(z,mul(p,t)),dscale(p,s,t,div)))
                return peel(p,w,hw,lt_le(big,le),other)
            return induction_case(p,u,hp,hu,big,lower)
        done=with_le(le1(proj(hu,0)),high,lambda e:rw(e,lambda k:dvd(k,w),div_one(w)))
        return intro(hu.f,intro_all([(w,suc(v))],intros([hw.f,le.f],done)))
    result=strong(u,prop,step)
    hv,small=map(hyp,[pure(p,v),LE(u,v)])
    return close([p,u,v],[hp,hu,hv,small],law(result,u,hu,v,succ_lt(v),hv,small))

def remove_proof():
    p,u,x,y,z=variables(5)
    hp,hu,nx,lz,h=map(hyp,[prime(p),pure(p,u),-dvd(p,x),LT(z,suc(y)),dvd(u,mul(x,z))])
    def prop(r):
        return IF(pure(p,r),Ball(z,suc(y),IF(dvd(r,mul(x,z)),dvd(r,z))))
    def step(ih):
        def high(big):
            def lower(s,es,hs,ls):
                pdiv=dtrans(p,u,mul(x,z),pure_dvd(p,u,hu,big),h)
                pd=rw(pa(12,x,z),lambda w:dvd(p,w),pdiv)
                dz=law(euclid,p,z,x,hp,pd,nx)
                def other(t,lt,et):
                    coord=combine(lift(et,lambda w:mul(x,w)),norm(mul(x,mul(p,t)),mul(p,mul(x,t))))
                    dv=rw(coord,lambda w:dvd(mul(p,s),w),rw(es,lambda r:dvd(r,mul(x,z)),h))
                    earlier=cancel_div(p,s,mul(x,t),pp(hp),dv)
                    div=law(ih(s,ls),hs,t,le_lt(last(lt),lz),earlier)
                    return rw(flip(et),lambda w:dvd(u,w),rw(flip(es),lambda r:dvd(r,mul(p,t)),dscale(p,s,t,div)))
                return read_div(dz,other)
            return induction_case(p,u,hp,hu,big,lower)
        result=with_le(le1(proj(hu,0)),high,lambda e:rw(e,lambda k:dvd(k,z),div_one(z)))
        return intro(hu.f,intro_all([(z,suc(y))],intro(h.f,result)))
    full=strong(u,prop,step)
    given=hyp(dvd(u,mul(x,y)))
    return close([p,u,x,y],[hp,hu,nx,given],law(full,u,hu,y,succ_lt(y),given))

def combine_power(p,x,u,y,hp,hu,nx,dx,du):
    def got(t,_,e):
        div=law(remove_power,p,u,x,t,hp,hu,nx,rw(e,lambda n:dvd(u,n),du))
        return rw(flip(e),lambda z:dvd(mul(x,u),z),dscale(x,u,t,div))
    return read_div(dx,got)
def grow_proof():
    p,u,v=variables(3)
    hp,hu,hv,lt=map(hyp,[prime(p),pure(p,u),pure(p,v),LT(u,v)])
    def found(t,_,e):
        pt=pure_factor(p,v,t,hv,rw(flip(e),lambda z:dvd(t,z),div_other(u,t)))
        le=hyp(LE(t,O))
        up=right(pa(10,u),left(flip(e),D.times_l(proj(hu,0),le)))
        big=prove_by_contra(le.f,lt,up)
        return right(flip(e),left(pa(12,u,p),D.times_l(proj(hu,0),le_div(proj(pt,0),pure_dvd(p,t,pt,big)))))
    answer=read_div(law(chain_power,p,u,v,hp,hu,hv,weak_lt(lt)),found)
    return close([p,u,v],[hp,hu,hv,lt],answer)

def setup_powers():
    global step_power,chain_power,remove_power,grow_power
    step_power=checkpoint('prime-power extension',step_proof())
    chain_power=checkpoint('power chain',chain_proof())
    remove_power=checkpoint('power cancellation',remove_proof())
    grow_power=checkpoint('separation',grow_proof())
    return pack(step_power,chain_power,remove_power,grow_power)
