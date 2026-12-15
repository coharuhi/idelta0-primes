"""Proof combinators for the prime argument. No changes to the LK checker."""
from common import *
import polynomial as P
from weighted_normal import setup_normal
import emit_lk
import sys
from itertools import count

# Run each generator once in a fresh process, after initializing the writer.
Z,O=W.Z,W.O
two=twice(O)
def vv(i,n):return list(map(V,range(i,i+n)))
fresh_names=count(420)
def fresh():return V(next(fresh_names))
def variables(n):return [fresh() for _ in range(n)]
def law(p,*args):
    for t in args:p=use(p,t) if isinstance(t,Fact) else at(p,t)
    return p
def inject(p,f):return Fact(OR(p.f,f),p.ctx,line('or',line('w',p.n,f),p.f,f))
def inject2(f,p):return intro(-f,p)
def decide(f,yes,no):
    q=Fact(OR(f,-f),frozenset(),line('or',identity(f),f,-f))
    return cases(q,yes(hyp(f)),no(hyp(-f)))
def either(p,l,r):
    a,b=D.data(p)
    return cases(p,l(hyp(a)),r(hyp(b)))
def close(xs,hs,p):
    return gens(xs,intros([h.f for h in hs],p))
def positive(x):return LT(Z,x)
def above(x):return LT(O,x)
def yes(x):return hyp(positive(x))
def same(t):return pa(15,t)
def le1(pos):return use(pa(7,D.data(pos)[1]),pos)
def succ_lt(x):return at(D.gt,x)
def disc(p):return D.discard(*D.data(p),p)
def under(p):return D.bounded_succ(p)
def last(p):
    x,b=D.data(p)
    return D.from_succ(x,W.expr[b][1],p)
def inc(p):return D.add_r(p,O)
def prod(a,b):return L(pa(9,D.data(a)[1]),D.mul_l(a,b))
def one_l(x):return combine(pa(12,O,x),pa(10,x))
def num(n):
    if n==0:return Z
    return O if n==1 else suc(num(n-1))
def power(a,n):
    if n==0:return O
    return a if n==1 else mul(power(a,n-1),a)
def code(b,i,j):return add(mul(b,i),j)
norm,adjust,derive=setup_normal()
def balance(x,y,*es):
    """Prove x=y by cancelling the common polynomial in a sum of equalities."""
    lefts,rights=same_le(es[0]),same_le(flip(es[0]))
    for e in es[1:]:
        lefts=plus_bounds(lefts,same_le(e))
        rights=plus_bounds(rights,same_le(flip(e)))
    return D.anti(derive(x,y,lefts),derive(y,x,rights))
def less(x,y,*le):return last_strict(derive(suc(x),y,*le))
def last_strict(p):
    y,sx=D.data(p)
    return lt_le(succ_lt(W.expr[sx][1]),p)
def factor_bounds(pos,e):
    # e : x = a*b
    x,m=D.data(e)
    a,b=W.expr[m][1:]
    def pos_a(a,b,e):
        h=hyp(LE(a,Z))
        z=D.anti(h,pa(5,a))
        bad=combine(e,lift(z,lambda u:mul(u,b)),pa(12,Z,b),pa(9,b))
        return prove_by_contra(h.f,H(bad,pos),same(Z))
    pa0=pos_a(a,b,e)
    pb0=pos_a(b,a,trans(e,pa(12,a,b)))
    return pa0,pb0,right(flip(e),right(pa(12,b,a),D.factor(pb0,a))),right(flip(e),D.factor(pa0,b))
def gap_value(le,fn):
    y,x=D.data(le)
    d=fresh()
    target=Bex(d,suc(y),EQ(y,add(x,d)))
    raw=IF(LT(x,y),Bex(d,suc(y),EQ(add(x,d),y)))
    def diff(h):return get(use(fact(raw,line('pa',4,x,y,d)),h),d,lambda ld,e:give(target,d,ld,flip(e)))
    same0=lambda e:give(target,Z,at(D.zgt,y),combine(flip(e),flip(pa(1,x))))
    return get(with_le(le,diff,same0),d,lambda ld,e:fn(d,ld,e))
def divide(n,b,pos,fn):
    q,r=variables(2)
    return wrap_ex(law(D.div,b,pos,n),[q,r],lambda lq,lr,e:fn(q,r,lq,lr,e))
def strong(t,prop,step):
    i,v=variables(2)
    def prior(i):return Ball(t,i,prop(t))
    base=intro_all([(t,Z)],absurd(hyp(LT(t,Z)),pa(5,t),prop(t)))
    ih=hyp(prior(i))
    earlier=inst(ih,t,hyp(LT(t,i)))
    e=hyp(EQ(t,i))
    now=step(lambda w,lt:inst(ih,w,H(e,lt)))
    assert now.f==prop(t)
    advance=cases(use(at(D.last,t,i),hyp(LT(t,suc(i)))),earlier,now)
    proved=induction(i,prior(i),base,intro_all([(t,suc(i))],advance))
    return gen(t,at(gen(v,inst(at(proved,suc(v)),v,succ_lt(v))),t))
def nest(box,body):
    for x,b in reversed(box):body=Bex(x,b,body)
    return body
def many_get(p,n,fn):
    ts=variables(n)
    return wrap_ex(p,ts,lambda *data:fn(*ts,*data))
def emit_witness(goal,*args):
    return intro_exists(goal,list(zip(args[:-1:2],args[1:-1:2])),args[-1])
def extremum(test,b,t,lt,hit,fn,maximum=False):
    """An interval search by bounded induction. Minimality is a one-sided test."""
    x,y,k=variables(3)
    def cmp(a,c):return LE(c,a) if maximum else LE(a,c)
    def best(k,x):return AND(test(x),Ball(y,k,IF(test(y),cmp(x,y))))
    def exists(k):return Bex(x,k,best(k,x))
    def none(k):return Ball(y,k,-test(y))
    def prop(k):return OR(none(k),exists(k))
    base=inject(intro_all([(y,Z)],absurd(hyp(LT(y,Z)),pa(5,y),-test(y))),exists(Z))
    ly=hyp(LT(y,suc(k)))
    hy=hyp(test(y))
    def extend(old,new):
        return either(law(D.last,y,k,ly),old,new)
    def put(z,lz,tz,at_y):
        best_y=intro_all([(y,suc(k))],intro(hy.f,at_y))
        r=give(exists(suc(k)),z,lz,pair(tz,best_y))
        return inject2(none(suc(k)),r)
    def new_high(h):
        return put(k,succ_lt(k),h,last(ly))
    def empty(old):
        def new(h):
            if maximum:return new_high(h)
            return put(k,succ_lt(k),h,extend(lambda l:absurd(hy,inst(old,y,l),LE(k,y)),lambda e:same_le(flip(e))))
        def empty1(n):
            ny=extend(lambda l:inst(old,y,l),lambda e:rw(flip(e),lambda z:-test(z),n))
            return inject(intro_all([(y,suc(k))],ny),exists(suc(k)))
        return decide(test(k),new,empty1)
    def previous(lx,body):
        hx,prior=split(body)
        def stay(n=None):
            def top(e):
                if maximum:return absurd(hy,rw(flip(e),lambda z:-test(z),n),LE(y,x))
                return right(flip(e),weak_lt(lx))
            return put(x,lt_trans(lx,succ_lt(k)),hx,extend(lambda l:law(prior,y,l,hy),top))
        return decide(test(k),new_high,stay) if maximum else stay()
    step=either(hyp(prop(k)),empty,lambda e:get(e,x,previous))
    result=at(induction(k,prop(k),base,step),b)
    def found(l,p):
        ok,g=split(p)
        return fn(x,l,ok,lambda z,lz,hz:law(g,z,lz,hz))
    # Derive the existence statement first to keep the callback out of the induction.
    have=either(result,lambda n:absurd(hit,inst(n,t,lt),exists(b)),lambda ex:ex)
    return get(have,x,found)
def checkpoint(name,p):
    assert not p.ctx,(name,[show(x,6) for x in p.ctx])
    print(name,W.total_lines,len(W.expr),flush=True)
    return p

