"""Canonical smooth part before a prime, and the first prime that crosses a bit."""
from powers import *
from lengths import log_of, same_log, log_bound, monotone, log_pos, product_bounds, log_axioms
import lengths as logs

def below(p,x):
    r=V(3322)
    return Ball(r,suc(x),chain(prime(r),dvd(r,x),LT(r,p)))
def prior(y,p,M):
    t=V(3323)
    return conj(positive(M),dvd(M,y),below(p,M),Ball(t,suc(y),chain(dvd(t,y),below(p,t),LE(t,M))))
def earlier(p,x,px,low,r,hr,dr):
    return law(low,r,under(le_div(px,dr)),hr,dr)
def maximal(y,py,p,pr,x,dx,bx):
    return law(split(pr,4)[-1],x,under(le_div(py,dx)),dx,bx)
def prior_unique(y,py,p,M,N,first,second):
    _,dm,bm,_=split(first,4)
    _,dn,bn,_=split(second,4)
    return D.anti(maximal(y,py,p,second,M,dm,bm),maximal(y,py,p,first,N,dn,bn))
def prior_exists():
    y,p,M=variables(3)
    py=yes(y)
    r=V(3322)
    goal=Bex(M,suc(y),prior(y,p,M))
    def test(t):return AND(dvd(t,y),below(p,t))
    h=hyp(prime(r))
    bad=absurd(proj(h,0),last(hyp(LT(r,suc(O)))),LT(r,p))
    low=intro_all([(r,suc(O))],intros([h.f,dvd(r,O)],bad))
    def put(z,lz,hit,mx):
        dz,bz=split(hit)
        t=V(3323)
        lt,dt,bt=map(hyp,[LT(t,suc(y)),dvd(t,y),below(p,t)])
        high=intro_all([(t,suc(y))],intros([dt.f,bt.f],mx(t,lt,pair(dt,bt))))
        return give(goal,z,lz,pack(pos_div(py,dz),dz,bz,high))
    return close([y,p],[py],extremum(test,suc(y),O,under(le1(py)),pair(div_one(y),low),put,True))

def extend_prior(y,p,M,u,hp,pr,hu,du):
    pm,dm,bm,_=split(pr,4)
    d=hyp(dvd(p,M))
    nx=prove_by_contra(d.f,earlier(p,M,pm,bm,p,hp,d),same(p))
    return combine_power(p,M,u,y,hp,hu,nx,dm,du)
def earlier_proof():
    y,p,M,u,q,N=variables(6)
    hs=list(map(hyp,[positive(y),prime(p),prior(y,p,M),pure(p,u),dvd(u,y),prior(y,q,N),LT(p,q)]))
    py,hp,pr,hu,du,second,lt=hs
    pm,_,bm,_=split(pr,4)
    div=extend_prior(y,p,M,u,hp,pr,hu,du)
    r=V(3322)
    hr,dr=map(hyp,[prime(r),dvd(r,mul(M,u))])
    low=product_cases(r,M,u,hr,dr,lambda d:lt_trans(earlier(p,M,pm,bm,r,hr,d),lt),
                       lambda d:L(flip(identifies(hu,hr,d)),lt))
    b=intro_all([(r,suc(mul(M,u)))],intros([hr.f,dr.f],low))
    return close([y,p,M,u,q,N],hs,maximal(y,py,q,second,mul(M,u),div,b))

def strip():
    # Split off the largest power of p in an integer supported on primes <= p.
    p,x,v,w=variables(4)
    hp,px,bx=map(hyp,[prime(p),positive(x),below(suc(p),x)])
    goal=nest([(v,suc(x)),(w,suc(x))],conj(pure(p,v),dvd(v,x),EQ(x,mul(v,w)),below(p,w)))
    def test(u):return AND(pure(p,u),dvd(u,x))
    def best(u,lu,hit,mx):
        hu,du=split(hit)
        def take(t,lt,e):
            dt=rw(flip(e),lambda z:dvd(t,z),div_other(u,t))
            r=V(3322)
            hr,dr=map(hyp,[prime(r),dvd(r,t)])
            small=last(earlier(suc(p),x,px,bx,r,hr,dtrans(r,t,x,dr,dt)))
            def clash(ep):
                dp=rw(ep,lambda a:dvd(a,t),dr)
                pu=mul(p,u)
                div0=rw(flip(e),lambda z:dvd(mul(u,p),z),dscale(u,p,t,dp))
                div=rw(pa(12,u,p),lambda z:dvd(z,x),div0)
                wrong=mx(pu,under(le_div(px,div)),pair(law(step_power,p,u,hp,hu),div))
                large=L(one_l(u),D.mul_lt(proj(hp,0),proj(hu,0)))
                return absurd(large,wrong,LT(r,p))
            bd=with_le(small,lambda l:l,clash)
            low=intro_all([(r,suc(t))],intros([hr.f,dr.f],bd))
            return emit_witness(goal,u,lu,t,lt,pack(hu,du,e,low))
        return read_div(du,take)
    return close([p,x],[hp,px,bx],extremum(test,suc(x),O,under(le1(px)),pair(pure_one(p),div_one(x)),best,True))

def over(x,j):
    k=V(2010)
    return Bex(k,x,AND(R(x,k),LT(j,k)))
def over_put(x,px,lx,lj):
    return give(over(x,D.data(lj)[0]),D.data(lx)[1],log_bound(x,px,lx),pair(lx,lj))
def over_mono(x,y,j,px,py,le,old):
    def read(i,_,data):
        xi,lt=split(data)
        return log_of(y,py,lambda k,lk,yk:give(over(y,j),k,lk,pair(yk,lt_le(lt,monotone(px,py,xi,yk,le)))))
    return many_get(old,1,read)
def crossing():
    y,j,p,M,u,x=variables(6)
    py,high=map(hyp,[positive(y),over(y,j)])
    goal=nest([(p,suc(y)),(M,suc(y)),(u,suc(y))],
           conj(prime(p),prior(y,p,M),-over(M,j),pure(p,u),dvd(u,y),over(mul(M,u),j)))
    def test(c):return Bex(x,suc(y),conj(dvd(x,y),below(suc(c),x),over(x,j)))
    r=V(3322)
    bounded=intro_all([(r,suc(y))],intros([prime(r),dvd(r,y)],hyp(LT(r,suc(y)))))
    start=give(test(y),y,succ_lt(y),pack(div_self(y),bounded,high))
    def least(c,lc,hit,min0):
        def read(t,lt,data):
            dt,bt,tall=split(data,3)
            pt=pos_div(py,dt)
            def big(k,lk,obs):
                e=hyp(EQ(O,t))
                eq=same_log(t,pt,proj(obs,0),rw(e,lambda v:R(v,Z),logs.zero))
                return prove_by_contra(e.f,H(eq,proj(obs,1)),pa(5,j))
            above1=lt_of_ne(pt,many_get(tall,1,big))
            def from_prime(s,ls,body):
                hs,ds=split(body)
                return lt_le(pp(hs),last(law(bt,s,ls,hs,ds)))
            pc=many_get(law(exists_prime,t,above1),1,from_prime)
            def predecessor(a,la,ea):
                # c=1+a. Any candidate supported strictly below c is too small.
                ea=trans(ea,pa(3,O,a))
                def small(z,lz,dz,bz):
                    lower=rw(ea,lambda w:below(w,z),bz)
                    wanted=hyp(over(z,j))
                    prev=give(test(a),z,lz,pack(dz,lower,wanted))
                    eq=min0(a,lt_trans(H(flip(ea),succ_lt(a)),lc),prev)
                    return prove_by_contra(wanted.f,H(flip(ea),succ_lt(a)),eq)
                notprime=hyp(-prime(c))
                hr,dr=map(hyp,[prime(r),dvd(r,t)])
                def impossible(eq):return absurd(rw(eq,prime,hr),notprime,LT(r,c))
                low=with_le(last(earlier(suc(c),t,pt,bt,r,hr,dr)),lambda l:l,impossible)
                low0=intro_all([(r,suc(t))],intros([hr.f,dr.f],low))
                hp=prove_by_contra(notprime.f,tall,small(t,lt,dt,low0))
                def previous(m,lm,pr):
                    pm,dm,bm,_=split(pr,4)
                    before=small(m,lm,dm,bm)
                    def parts(v,w,lv,lw,vals):
                        hv,dv,eq,bw=split(vals,4)
                        dw=rw(flip(eq),lambda z:dvd(w,z),div_other(v,w))
                        limit=maximal(y,py,c,pr,w,dtrans(w,t,y,dw,dt),bw)
                        le=left(combine(pa(12,w,v),flip(eq)),D.times_r(limit,proj(hv,0)))
                        hi=over_mono(t,mul(m,v),j,pt,prod(pm,proj(hv,0)),le,tall)
                        return emit_witness(goal,c,lc,m,lm,v,lt_le(lv,inc(last(lt))),
                            pack(hp,pr,before,hv,dtrans(v,t,y,dv,dt),hi))
                    return many_get(law(split_power,c,t,hp,pt,bt),2,parts)
                return many_get(law(get_prior,y,c,py),1,previous)
            return gap_value(le1(pc),predecessor)
        return many_get(hit,1,read)
    return close([y,j],[py,high],extremum(test,suc(y),y,succ_lt(y),start,least))
def lt_of_ne(pos,ne):
    t=D.data(pos)[1]
    return with_le(le1(pos),lambda l:l,lambda e:absurd(e,ne,above(t)))

def setup_cuts():
    global get_prior,before_prime,split_power,cross_prime
    get_prior=checkpoint('smooth maximum',prior_exists())
    before_prime=checkpoint('ordered primes',earlier_proof())
    split_power=checkpoint('remove largest pure factor',strip())
    cross_prime=crossing()
    return checkpoint('first prime above a threshold',intros(log_axioms(),pack(get_prior,before_prime,split_power,cross_prime)))

