"""One distinguished row per prime. All the other rows use a cyclic distance."""
from slots import *

def top(a,x,p,k):
    i,u=V(3324),V(3325)
    return AND(LT(k,a),Ball(i,a,Ball(u,suc(add(x,a)),chain(pure(p,u),dvd(u,add(x,i)),dvd(u,add(x,k))))))
def first(a,x,p,k):
    j=V(3326)
    return AND(top(a,x,p,k),Ball(j,a,IF(top(a,x,p,j),LE(k,j))))
def distinguished():
    a,x,p,j=variables(4)
    pa0,hp=yes(a),hyp(prime(p))
    goal=Bex(j,a,first(a,x,p,j))
    def test(t):return AND(pure(p,t),Bex(j,a,dvd(t,add(x,j))))
    first_hit=give(Bex(j,a,dvd(O,add(x,j))),Z,pa0,div_one(add(x,Z)))
    lo=under(le_le(le1(pa0),right(pa(3,a,x),D.in_sum(a,x))))
    def maximum(t,lt,data,mx):
        ht,row=split(data)
        def found(k,lk,dk):
            i,u=V(3324),V(3325)
            li,lu,hu,du=map(hyp,[LT(i,a),LT(u,suc(add(x,a))),pure(p,u),dvd(u,add(x,i))])
            bound=mx(u,lu,pair(hu,give(Bex(j,a,dvd(u,add(x,j))),i,li,du)))
            transitive=dtrans(u,t,add(x,k),law(chain_power,p,u,t,hp,hu,ht,bound),dk)
            good=pair(lk,intro_all([(i,a),(u,suc(add(x,a)))],intros([hu.f,du.f],transitive)))
            def choose_first(b,lb,tb,minimum):
                r=V(3326)
                lr,hr=hyp(LT(r,a)),hyp(top(a,x,p,r))
                return give(goal,b,lb,pair(tb,intro_all([(r,a)],intro(hr.f,minimum(r,lr,hr)))))
            return extremum(lambda i:top(a,x,p,i),a,k,lk,good,choose_first)
        return many_get(row,1,found)
    out=extremum(test,suc(add(x,a)),O,lo,pair(pure_one(p),first_hit),maximum,True)
    return close([a,x,p],[pa0,hp],out)
def first_eq(k,i,hk,hi):
    tk,mk=split(hk)
    ti,mi=split(hi)
    return D.anti(law(mk,i,proj(ti,0),ti),law(mi,k,proj(tk,0),tk))
def mark(p,c):return OR(AND(EQ(c,Z),EQ(p,two)),AND(positive(c),EQ(p,suc(twice(c)))))
def prime_mark():
    a,b,p,c=variables(4)
    hs=list(map(hyp,[prime(p),LE(p,a),LT(a,twice(suc(b)))]))
    hp,le,hi=hs
    goal=Bex(c,suc(b),mark(p,c))
    def rem(q,r,lq,lr,e):
        low,_=D.under(two,p,twice_pos(pa(6)),q,r,lr,e)
        bad=hyp(LE(suc(b),q))
        wrong=le_le(left(norm(mul(two,suc(b)),twice(suc(b))),D.times_l(twice_pos(pa(6)),bad)),le_le(low,le))
        fit=prove_by_contra(bad.f,hi,wrong)
        def even(z):
            rep=combine(e,lift(flip(z),lambda v:add(mul(two,q),v)),pa(1,mul(two,q)))
            dp=multiple(two,q,p,rep)
            equal=law(proj(hp,1),two,under(le_div(pp(hp),dp)),dp)
            ans=either(equal,lambda t:reject(H(t,succ_lt(O)),EQ(p,two)),flip)
            return give(goal,Z,at(D.zgt,b),inject(pair(refl(Z),ans),AND(positive(Z),EQ(p,suc(twice(Z))))))
        def odd(pr):
            one=D.anti(le1(pr),last(lr))
            rep=combine(e,lift(flip(one),lambda v:add(mul(two,q),v)),norm(suc(mul(two,q)),suc(twice(q))))
            neg=hyp(LE(q,Z))
            wrong=derive(p,O,same_le(rep),neg,neg)
            pq=prove_by_contra(neg.f,proj(hp,0),wrong)
            return give(goal,q,fit,inject2(AND(EQ(q,Z),EQ(p,two)),pair(pq,rep)))
        return caseZero(r,even,odd)
    return close([a,b,p],hs,divide(p,two,twice_pos(pa(6)),rem))
def mark_unique(p,q,m,n):
    def ok(t,v):return trans(proj(t,1),flip(proj(v,1)))
    def wrong(t,v):return reject(H(proj(t,0),proj(v,0)),EQ(p,q))
    return either(m,lambda f:either(n,lambda g:ok(f,g),lambda g:wrong(f,g)),
                    lambda f:either(n,lambda g:wrong(g,f),lambda g:ok(f,g)))

def wrap_alt(a,u,i,k,d):
    q=V(3327)
    return Bex(q,suc(a),conj(LE(mul(u,q),a),LT(a,mul(u,suc(q))),EQ(add(mul(u,suc(q)),i),add(k,d))))
def wrapped(a,u,i,k,d):return OR(EQ(i,add(k,d)),wrap_alt(a,u,i,k,d))
def offset(x,u,i,k,pu,di,dk,lt,fn):
    # i < k and u divides both x+i, x+k.
    def take(z,_,e):
        eq=combine(lift(e,lambda v:add(x,v)),flip(pa(2,x,i,z)))
        dz=dsub(u,add(x,i),z,pu,di,rw(eq,lambda v:dvd(u,v),dk))
        bad=hyp(LE(z,Z))
        pz=prove_by_contra(bad.f,lt,derive(k,i,same_le(e),bad))
        return fn(z,e,pz,dz)
    return gap_value(weak_lt(lt),take)
def wrap_existence():
    x,a,u,i,k,d=variables(6)
    hs=list(map(hyp,[positive(u),LT(i,a),LT(k,a),-EQ(i,k),dvd(u,add(x,i)),dvd(u,add(x,k))]))
    pu,li,lk,ne,di,dk=hs
    goal=Bex(d,suc(a),conj(positive(d),dvd(u,d),wrapped(a,u,i,k,d)))
    def easy(lt):
        def done(t,e,pt,dt):
            le=derive(t,a,same_le(flip(e)),weak_lt(li),pa(5,k))
            return give(goal,t,under(le),pack(pt,dt,inject(e,wrap_alt(a,u,i,k,t))))
        return offset(x,u,k,i,pu,dk,di,lt,done)
    def turn(lt):
        def divided(q,r,lq,lr,rep):
            low,high=D.under(u,a,pu,q,r,lr,rep)
            T=mul(u,suc(q))
            def from_gap(z,e,pz,dz):
                top=lt_trans(lk,high)
                def put(t,_,eq):
                    neg=hyp(LE(t,Z))
                    pt=prove_by_contra(neg.f,top,derive(T,k,same_le(eq),neg,pa(5,i)))
                    up=derive(t,a,same_le(flip(eq)),same_le(flip(e)),le_div(pz,dz),low)
                    part=balance(T,add(z,t),eq,e)
                    dt=dsub(u,z,t,pu,dz,rw(part,lambda n:dvd(u,n),div_prod(u,suc(q))))
                    alt=give(wrap_alt(a,u,i,k,t),q,lq,pack(low,high,eq))
                    return give(goal,t,under(up),pack(pt,dt,inject2(EQ(i,add(k,t)),alt)))
                return gap_value(weak_lt(lt_le(top,D.in_sum(T,i))),put)
            return offset(x,u,i,k,pu,di,dk,lt,from_gap)
        return divide(a,u,pu,divided)
    return close([x,a,u,i,k],hs,tri(i,k,turn,lambda e:absurd(e,ne,goal),easy))
def wrap_injective():
    a,u,i,k,d,j=variables(6)
    hs=list(map(hyp,[positive(u),LT(i,a),LT(j,a),wrapped(a,u,i,k,d),wrapped(a,u,j,k,d)]))
    pu,li,lj,wi,wj=hs
    goal=EQ(i,j)
    def impossible(t,lt,g):
        def later(q,_,data):
            low,hi,e=split(data,3)
            return absurd(lt,right(combine(e,flip(t)),le_le(weak_lt(hi),D.in_sum(*W.expr[D.data(e)[0]][1:]))),goal)
        return many_get(g,1,later)
    def same_side(g,h):
        def match(q,lq,v,r,lr,w):
            l1,h1,e=split(v,3)
            l2,h2,t=split(w,3)
            e0=D.compare(pu,q,r,l1,h1,l2,h2)
            return cancel_left(combine(lift(flip(e0),lambda z:add(mul(u,suc(z)),i)),e,flip(t)),i,j)
        return many_get(g,1,lambda *b:many_get(h,1,lambda *c:match(*b,*c)))
    result=either(wi,lambda e:either(wj,lambda f:trans(e,flip(f)),lambda h:impossible(e,li,h)),
                     lambda g:either(wj,lambda f:impossible(f,lj,g),lambda h:same_side(g,h)))
    return close([a,u,i,k,d,j],hs,result)

def setup_rows():
    global select_row,prime_code,make_wrap,unique_wrap
    select_row=checkpoint('first maximal row',distinguished())
    prime_code=checkpoint('odd-prime codes',prime_mark())
    make_wrap=checkpoint('cyclic displacement',wrap_existence())
    unique_wrap=checkpoint('recovery of row index',wrap_injective())
    return pack(select_row,prime_code,make_wrap,unique_wrap)

