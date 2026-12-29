"""Plain WPHP(R) with an explicit size guard and its closed finite instances."""
import sys
import reuse
import inst as specialize
import amplify as amp
from common import *
import polynomial as P
from pathlib import Path


def setup_log(name="frame_logs"):
    setup("certs/narrow/"+name+".lk")
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    import lengths as lg
    lg.setup_lengths()
    return lg


def build():
    lg=setup_log()
    from leanless import space as f, finite as g
    n,X,e,k=f.vv(3800,4)
    h=suc(e)
    s=suc(suc(h))
    py,px=f.yes(n),f.yes(X)
    ly,lx=hyp(R(n,e)),hyp(R(X,k))
    room=hyp(LE(mul(s,s),k))
    ls=lt_le(f.succ_lt(suc(h)),le_le(D.factor(at(D.zgt,suc(h)),s),room))
    one,two,prod0=f.small_power(W.O),f.small_power(f.two),reuse.copy('capacity/product')
    def radix(A,lt,g0):
        da,la=split(g0)
        def pred(m,lm,raw):
            base=trans(raw,pa(3,W.O,m))
            ample=f.law(D.pred,h,m,H(base,lg.log_bound(A,proj(da,0),la)))
            rk=cut(ample,f.make_rank(A,m,h,X,base,da,la,px,lx,room,prod0,one))
            clock=f.make_clock(A,m,h,X,base,da,la,ample,rk)
            def complete(q,t,lq,lt0,info):
                pq,lq0,zero,top,tick=split(info,5)
                fit=weak_lt(f.log_smaller(py,pq,ly,lq0,f.succ_lt(e)))
                table=pack(ample,base,da,rk,zero,top,tick,fit)
                box=[(A,X),(m,suc(A)),(q,A),(t,mul(A,X))]
                return f.emit_witness(f.nest(box,table.f),A,lt,m,lm,q,lq,t,lt0,table)
            return f.many_get(clock,2,complete)
        return f.gap_value(f.le1(proj(da,0)),pred)
    r=f.many_get(f.powers(prod0,one,two,X,px,suc(h),lx,ls),1,radix)
    ok=f.close([n,X,e,k],[py,px,ly,lx,room],r)
    initial,first=g.initial()
    step=g.raise_step()
    W.finish(intros(lg.log_axioms(),pack(ok,first,step)))


def clause(n):
    return IF(amp.total(twice(n),n),amp.collision(twice(n),n))


def singleton():
    z,o=W.Z,W.O
    t=hyp(amp.total(twice(o),o))
    def row(x,lt):
        def hit(l,r):
            v=D.data(l)[0]
            iszero=tri(z,v,lambda p:absurd(use(pa(7,v),p),l,EQ(v,z)),
                 flip,lambda neg:absurd(neg,pa(5,v),EQ(v,z)))
            return rw(iszero,lambda u:R(x,u),r)
        return get(inst(t,x,lt),V(170),hit)
    two=twice(o)
    a=pa(6)
    b=at(D.gt,o)
    different=prove_by_contra(EQ(z,o),D.L(hyp(EQ(z,o)),a),pa(15,o))
    clash=intro_exists(amp.collision(two,o),[(z,lt_trans(a,b)),(o,b),(z,a)],
                       pack(row(z,lt_trans(a,b)),row(o,b),different))
    return intro(t.f,clash)


def finish(depth=None,compressed=False):
    from concrete import permutation,logarithm
    key='wphp_size' if depth is None else 'wphp_range'
    if compressed:key='cutoff'+str(depth)
    setup('certs/narrow/'+key+'.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    oracle=logarithm()
    argument=specialize.copy('narrow/frame_logs',oracle)
    available,start,step=split(apply(argument,total,laws),3)
    n=V(141)
    y,X,e,k=[V(z) for z in range(3800,3804)]
    h=suc(e)
    s=suc(suc(h))
    guards=[LT(W.Z,y),LT(W.Z,X),oracle(y,e),oracle(X,k),LE(mul(s,s),k)]
    ready=apply(at(available,y,X,e,k),*map(hyp,guards))
    pos=hyp(LT(W.Z,n))
    bound=hyp(LE(n,y))
    proof0=reuse.copy('narrow/tiny')
    def got(A,m,q,w):
        def use_frame(la,lm,lq,lw,data):
            low,base,dy,rank,initial,last,tick,fit=split(data,8)
            inst0=at(proof0,h,A,X,m,q,h,w,n)
            def more(big):
                return apply(inst0,low,base,dy,rank,lq,pa(15,h),lw,initial,last,tick,big,le_le(bound,fit))
            def unit(eq0):return rw(eq0,clause,singleton())
            return D.with_le(use(pa(7,n),pos),more,unit)
        return wrap_ex(ready,[A,m,q,w],use_frame)
    th=gen(n,intros([pos.f,bound.f],got(*map(V,range(1800,1804)))))
    closed=gens([y,X,e,k],intros(guards,th))
    if depth is None:
        W.finish(pack(total,laws,closed))
    else:
        z=twice(W.O)
        x=W.O
        for _ in range(16):x=twice(x)
        if compressed:
            from leanless.ladder import binary_steps
            p,z,x=binary_steps(start,step,z,x,depth)
        else:
            p=start
            for _ in range(depth):
                p=use(at(step,z,x),p)
                z,x=mul(z,z),mul(mul(x,x),mul(x,x))
        pz,px,logs=split(p,3)
        def body(le,lk,info):
            return apply(at(closed,z,x,e,k),pz,px,*split(info,3))
        out=wrap_ex(logs,[e,k],body)
        assert out.f==A(n,chain(LT(W.Z,n),LE(n,z),clause(n)))
        W.finish(out)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if sys.argv[1]=='frame':build()
    elif sys.argv[1]=='size':finish()
    else:finish(int(sys.argv[1]))
