"""An ordered interval of bit positions for each step in a prime factorization."""
from cuts import *

def slot(y,p,v,M,h,k,l):
    return conj(prime(p),prior(y,p,M),pure(p,v),dvd(mul(p,v),y),R(p,k),R(mul(M,v),l),LE(h,k))
def start(M,v):return mul(M,v)
def end(M,v,p):return mul(start(M,v),p)
def slotno(l,h):return add(twice(l),h)
def slot_end(y,p,v,M,hp,pr,hv,div):
    hu=law(step_power,p,v,hp,hv)
    d=extend_prior(y,p,M,mul(p,v),hp,pr,hu,div)
    return rw(norm(mul(M,mul(p,v)),end(M,v,p)),lambda t:dvd(t,y),d)
def start_pos(pr,hv):return prod(proj(pr,0),proj(hv,0))

def slot_cover():
    y,j=variables(2)
    vs=variables(6)
    py,high=map(hyp,[positive(y),over(y,j)])
    goal=nest([(a,suc(y)) for a in vs],AND(slot(y,*vs),EQ(j,add(vs[-1],vs[3]))))
    def read(p,M,u,lp,lM,lu,data):
        hp,pr,base,hu,du,hi=split(data,6)
        def test(z):return conj(pure(p,z),dvd(z,y),over(mul(M,z),j))
        def least(z,lz,hit,mn):
            hz,dz,high=split(hit,3)
            def one(e):
                back=combine(lift(flip(e),lambda w:mul(M,w)),pa(10,M))
                return absurd(rw(back,lambda t:over(t,j),high),base,goal)
            def bigger(big):
                def small(v,e,hv,lt):
                    lv=lt_trans(lt,lz)
                    div=rw(e,lambda w:dvd(w,y),dz)
                    dv=dtrans(v,mul(p,v),y,div_other(p,v),div)
                    bad=hyp(over(mul(M,v),j))
                    before=prove_by_contra(bad.f,lt,mn(v,lv,pack(hv,dv,bad)))
                    eq=combine(lift(e,lambda w:mul(M,w)),norm(mul(M,mul(p,v)),end(M,v,p)))
                    after=rw(eq,lambda w:over(w,j),high)
                    ps=start_pos(pr,hv)
                    pe=prod(ps,pp(hp))
                    def read_slot(k,lk,pk,l,ll,sl,r,lr,above_j):
                        er,ltjr=split(above_j)
                        up=product_bounds(ps,pp(hp),sl,pk,er)[1]
                        cap=last(lt_le(ltjr,up))
                        low=prove_by_contra(LT(j,l),give(over(start(M,v),j),l,ll,pair(sl,hyp(LT(j,l)))),before)
                        endpoint=le_div(py,slot_end(y,p,v,M,hp,pr,hv,div))
                        sy=le_le(right(pa(12,p,start(M,v)),D.factor(pp(hp),start(M,v))),endpoint)
                        def offset(h,lh,ej):
                            hk=derive(h,k,cap,same_le(flip(ej)))
                            lower=lt_trans(lk,lp)
                            body=pack(hp,pr,hv,div,pk,sl,hk)
                            return emit_witness(goal,p,lp,v,lv,M,lM,h,le_lt(hk,lower),k,lower,l,lt_trans(ll,under(sy)),pair(body,ej))
                        return gap_value(low,offset)
                    return log_of(p,pp(hp),lambda *a:log_of(start(M,v),ps,lambda *b:many_get(after,1,lambda *c:read_slot(*a,*b,*c))))
                return induction_case(p,z,hp,hz,big,small)
            return with_le(le1(proj(hz,0)),bigger,one)
        return extremum(test,suc(y),u,lu,pack(hu,du,hi),least)
    return close([y,j],[py,high],many_get(law(cross_prime,y,j,py,high),3,read))

def slot_bound():
    # The unused width covers one rounding unit even when the new row has a smaller step.
    y,p,v,M,h,k,l,t,f=variables(9)
    given,pt,logt,limit=map(hyp,[slot(y,p,v,M,h,k,l),positive(t),R(t,f),LE(end(M,v,p),t)])
    hp,pr,hv,div,pk,sl,hk=split(given,7)
    ps=start_pos(pr,hv)
    pe=prod(ps,pp(hp))
    def read(r,lr,er):
        low=product_bounds(ps,pp(hp),sl,pk,er)[0]
        lower=le_le(low,monotone(pe,pt,er,logt,limit))
        one=le1(log_pos(proj(hp,0),pk))
        return less(slotno(l,h),twice(f),lower,lower,hk,one)
    return close([y,p,v,M,h,k,l,t,f],[given,pt,logt,limit],log_of(end(M,v,p),pe,read))

def slot_compare():
    y,p,v,M,h,k,l,q,w,N,g,b,r=variables(13)
    hs=list(map(hyp,[positive(y),slot(y,p,v,M,h,k,l),slot(y,q,w,N,g,b,r),EQ(slotno(l,h),slotno(r,g))]))
    py,first,second,eq=hs
    def order(left0,right0,p,v,M,h,k,l,q,w,N,g,b,r,e):
        hp,pr,hv,div,pk,sl,hk=split(left0,7)
        hq,pr2,hw,_,_,sr,_=split(right0,7)
        earlier=hyp(LT(p,q))
        low=law(before_prime,y,p,M,mul(p,v),q,N,py,hp,pr,law(step_power,p,v,hp,hv),div,pr2,earlier)
        low=left(norm(mul(M,mul(p,v)),end(M,v,p)),low)
        bad=le_le(low,right(pa(12,w,N),D.factor(proj(hw,0),N)))
        return prove_by_contra(earlier.f,L(e,law(doubled_width,y,p,v,M,h,k,l,mul(N,w),r,left0,start_pos(pr2,hw),sr,bad)),D.in_sum(twice(r),g))
    a=[p,v,M,h,k,l]
    b0=[q,w,N,g,b,r]
    eqp=D.anti(order(second,first,*b0,*a,flip(eq)),order(first,second,*a,*b0,eq))
    hp,pr,hv,_,_,sl,_=split(first,7)
    _,pr2,hw,_,_,sr,_=split(second,7)
    pr0=rw(flip(eqp),lambda a:prior(y,a,N),pr2)
    m_eq=prior_unique(y,py,p,M,N,pr,pr0)
    hw0=rw(flip(eqp),lambda a:pure(a,w),hw)
    def later(first,p,v,M,h,k,l,w,N,g,r,hp,pr,hv,hw,ep,em,e,sr):
        lt=hyp(LT(v,w))
        le=law(grow_power,D.data(proj(hp,0))[1],v,w,hp,hv,hw,lt)
        prod0=D.times_l(proj(pr,0),le)
        subst=lift(ep,lambda z:mul(M,mul(z,v)))
        low=left(combine(subst,norm(mul(M,mul(p,v)),end(M,v,p))),prod0)
        low=right(lift(em,lambda z:mul(z,w)),low)
        top=law(doubled_width,y,p,v,M,h,k,l,mul(N,w),r,first,prod(proj(rw(em,lambda x:prior(y,D.data(proj(hp,0))[1],x),pr),0),proj(hw,0)),sr,low)
        return prove_by_contra(lt.f,L(e,top),D.in_sum(twice(r),g))
    wv=later(first,p,v,M,h,k,l,w,N,g,r,hp,pr,hv,hw0,refl(p),m_eq,eq,sr)
    vw=later(second,q,w,N,g,b,r,v,M,h,l,hp,pr0,hw0,hv,eqp,flip(m_eq),flip(eq),sl)
    eqv=D.anti(vw,wv)
    samebase=P.both(m_eq,eqv,mul)
    ll=same_log(mul(M,v),start_pos(pr,hv),sl,rw(flip(samebase),lambda z:R(z,r),sr))
    corrected=rw(flip(ll),lambda z:EQ(slotno(l,h),slotno(z,g)),eq)
    return close([y,*a,*b0],hs,pack(eqp,eqv,cancel_left(corrected,h,g)))
def setup_slots():
    global cover_slot,doubled_width,unique_slot
    cover_slot=slot_cover()
    checkpoint('position cover',intros(log_axioms(),cover_slot))
    doubled_width=slot_bound()
    unique_slot=slot_compare()
    return checkpoint('transported position injectivity',intros(log_axioms(),pack(cover_slot,doubled_width,unique_slot)))

