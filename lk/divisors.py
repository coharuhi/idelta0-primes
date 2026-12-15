"""Divisibility and Euclid's lemma from a minimum positive multiplier."""
from base import *
def dvd(d,n):
    t=V(3319)
    return Bex(t,suc(n),EQ(n,mul(d,t)))
def prime(p):
    d=V(3320)
    return AND(above(p),Ball(d,suc(p),IF(dvd(d,p),OR(EQ(d,O),EQ(d,p)))))
def pp(hp):return lt_trans(pa(6),proj(hp,0))
def read_div(h,fn):
    t=fresh()
    return get(h,t,lambda lt,e:fn(t,lt,e))
def multiple(d,t,n,e):
    # Even for n=0 we must produce a bounded quotient.
    def zero(h):return give(dvd(d,n),Z,at(D.zgt,n),combine(flip(h),flip(pa(9,d))))
    def positive_n(p):return give(dvd(d,n),t,under(factor_bounds(p,e)[3]),e)
    return caseZero(n,zero,positive_n)
def div_one(n):return multiple(O,n,n,flip(one_l(n)))
def div_self(n):return multiple(n,O,n,flip(pa(10,n)))
def div_prod(x,y):return multiple(x,y,mul(x,y),refl(mul(x,y)))
def div_other(x,y):return multiple(y,x,mul(x,y),pa(12,x,y))
def le_div(pos,h):
    return read_div(h,lambda t,l,e:factor_bounds(pos,e)[2])
def pos_div(pos,h):
    return read_div(h,lambda t,l,e:factor_bounds(pos,e)[0])
def dtrans(a,b,c,h,g):
    def one(t,_,e):
        def two(u,__,f):
            return multiple(a,mul(t,u),c,combine(f,lift(e,lambda k:mul(k,u)),pa(11,a,t,u)))
        return read_div(g,two)
    return read_div(h,one)
def dscale(c,x,y,h):
    def found(t,_,e):
        return multiple(mul(c,x),t,mul(c,y),combine(lift(e,lambda z:mul(c,z)),flip(pa(11,c,x,t))))
    return read_div(h,found)
def dleft(d,x,y,h):
    return dtrans(d,x,mul(x,y),h,div_prod(x,y))
def dright(d,x,y,h):
    return dtrans(d,y,mul(x,y),h,div_other(x,y))
def dsub(d,x,y,pd,dx,ds):
    # d | x, d | x+y -> d | y.
    def first(i,_,ex):
        def second(j,__,ey):
            lo=left(ex,right(ey,D.in_sum(x,y)))
            def diff(t,lt,e):
                eq=combine(ey,lift(e,lambda z:mul(d,z)),pa(14,d,i,t),lift(flip(ex),lambda z:add(z,mul(d,t))))
                return multiple(d,t,y,cancel_left(eq,y,mul(d,t)))
            return gap_value(cancel_times(pd,lo),diff)
        return read_div(ds,second)
    return read_div(dx,first)
def prime_divisor():
    n=fresh()
    hi=hyp(above(n))
    def test(d):return AND(above(d),dvd(d,n))
    q=fresh()
    goal=Bex(q,suc(n),AND(prime(q),dvd(q,n)))
    def least(p,lp,hit,minimum):
        big,dn=split(hit)
        d=V(3320)
        ld,h=map(hyp,[LT(d,suc(p)),dvd(d,p)])
        dp=last(ld)
        # Explicit positive unit in the arithmetic context.
        unit=lt_le(pa(6),same(O))
        assert unit.f==positive(O)
        pd=pos_div(lt_trans(pa(6),big),h)
        def more(l):
            div=dtrans(d,p,n,h,dn)
            le=minimum(d,lt_le(ld,inc(last(lp))),pair(l,div))
            return inject2(EQ(d,O),D.anti(dp,le))
        part=with_le(le1(pd),more,lambda e:inject(flip(e),EQ(d,p)))
        pr=pair(big,intro_all([(d,suc(p))],intro(h.f,part)))
        return give(goal,p,lp,pair(pr,dn))
    return close([n],[hi],extremum(test,suc(n),n,succ_lt(n),pair(hi,div_self(n)),least))
def euclid_proof():
    p,x,y=variables(3)
    hp,prod0,ny=map(hyp,[prime(p),dvd(p,mul(x,y)),-dvd(p,y)])
    pos=pp(hp)
    def test(u):return AND(positive(u),dvd(p,mul(u,y)))
    def least(u,lu,hit,minimum):
        pu,du=split(hit)
        def divides(a,da):
            def rem(i,r,li,lr,e):
                s=mul(mul(u,i),y)
                eq=combine(lift(e,lambda z:mul(z,y)),distribute_right(mul(u,i),r,y))
                ds=rw(eq,lambda z:dvd(p,z),da)
                dx=rw(norm(mul(mul(u,y),i),s),lambda z:dvd(p,z),dleft(p,mul(u,y),i,du))
                dr=dsub(p,s,mul(r,y),pos,dx,ds)
                def nope(pr):
                    bad=minimum(r,lt_trans(lr,lu),pair(pr,dr))
                    return absurd(lr,bad,dvd(u,a))
                def done(z):
                    val=combine(e,lift(flip(z),lambda t:add(mul(u,i),t)),pa(1,mul(u,i)))
                    return give(dvd(u,a),i,li,val)
                return caseZero(r,done,nope)
            return divide(a,u,pu,rem)
        dp=divides(p,div_prod(p,y))
        dx=divides(x,prod0)
        def one(e):
            bad=rw(combine(lift(e,lambda t:mul(t,y)),one_l(y)),lambda z:dvd(p,z),du)
            return absurd(bad,ny,dvd(p,x))
        return either(law(proj(hp,1),u,lu,dp),one,lambda e:rw(e,lambda z:dvd(z,x),dx))
    r=extremum(test,suc(p),p,succ_lt(p),pair(pos,div_prod(p,y)),least)
    return close([p,x,y],[hp,prod0,ny],r)

def setup_divisors():
    global exists_prime,euclid
    exists_prime=checkpoint('prime divisor',prime_divisor())
    euclid=checkpoint('least multiplier',euclid_proof())
    return pair(exists_prime,euclid)

