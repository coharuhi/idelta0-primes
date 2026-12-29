"""Close all frame and weight parameters under existential bounds in the graph.

No comparison between two copies of the large formula is used.  A backwards
step for each possible value and induction on t suffice for functionality.
"""
from functools import cache
from common import *
from leanless.tiny import decide
from leanless import fastsum as fs
from leanless import tower as tw
from proof.library.wide_schema import rule
import sys
import flat


def vs(i,n):
    return list(map(V,range(i,i+n)))


def apply_all(p,*ps):
    for x,b in ps:p=inst(p,x,b)
    return p


def closure(raw,weight,extras,external,depth):
    h,B,U,b,N,K=xs=[tw.h,tw.B,tw.U,tw.b,tw.N,tw.K]
    X=[h,B,U,b,*extras]
    H,D0,U0,b0,*ys=external
    assert len(X)==len(external)
    Z,O=W.Z,W.O
    t,v,x,y,p,q,r=vs(3906,7)
    a,d,e,j,k=vs(1700,5)
    inside=at(raw,*xs)
    inputs,derived=flat.premises(inside,11)
    total=proj(derived,0)
    _,t0,ex=W.expr[-total.f]
    _,v0,bounded=W.expr[-ex]
    body=-W.expr[-bounded][2]
    all_eq=[hyp(EQ(u,i)) for u,i in zip(X,external)]
    def translate(f):
        for u,i in zip(X,external):f=sub(f,u,i)
        return f
    def pull(f):
        swaps=[]
        for u,i,eq in zip(X,external,all_eq):
            g=sub(f,u,i)
            if g!=f:
                swaps.append(subst_lemma(u,f,i,u))
                f=g
        pr=hyp(f)
        for t1 in reversed(swaps):
            left0=next(i for i in t1.ctx if i!=pr.f)
            _,s0,z0=W.expr[left0]
            pr=cut(flip(hyp(EQ(z0,s0))),cut(pr,t1))
        return pr
    if getattr(W,'parallel_transport',False):
        from leanless.parallel import simultaneous
        translate,pull=simultaneous(X,external,all_eq)
    out_inputs=list(map(translate,inputs))
    total,capped,_,zero,step=split(apply(inside,*map(pull,inputs)),5)
    wt,_,wu=map(hyp,out_inputs[5:8])
    # Prefix graph with the external arguments protected.
    @cache
    def original(t,v):return sub(sub(body,t0,t),v0,v)
    @cache
    def graph(t,v):
        f=original(t,v)
        for u,i in reversed(list(zip(X,external))):
            f=tw.let(u,i,f)
        return f
    def bind(proof):
        for u,i,eq in reversed(list(zip(X,external,all_eq))):
            f=tw.let(u,i,proof.f)
            proof=give(f,u,D.bounded_succ(same_le(eq)),pair(eq,proof))
        return proof
    def unbind(proof,fn):
        def loop(i,f):
            if i==len(X):return fn(f)
            return get(f,X[i],lambda _,data:cut(proj(data,0),loop(i+1,proj(data,1))))
        return loop(0,proof)
    def close(proof):
        for u,i,eq in reversed(list(zip(X,external,all_eq))):
            proof=use(at(gen(u,intro(eq.f,proof)),i),refl(i))
        return proof
    bv=all_eq[1]
    def inB(l):return H0(flip(bv),l)
    H0=D.H
    def outB(l):return H0(bv,l)
    def one_value(l,g):
        return give(Bex(v,D0,graph(t,v)),v,outB(l),bind(g))
    exist=gen(t,close(get(at(total,t),v,one_value)))
    def bound(l,g):
        return unbind(g,lambda f:use(inst(at(capped,t),x,inB(l)),f))
    lx=hyp(LT(x,D0))
    gx=hyp(graph(t,x))
    limit=gen(t,gen(x,intros([lx.f,gx.f],bound(lx,gx))))
    lp=hyp(LT(p,D0))
    gp=hyp(graph(Z,p))
    base=gen(p,intros([lp.f,gp.f],unbind(gp,lambda f:use(inst(zero,p,inB(lp)),f))))
    # The clip used by fastsum is zero after N.
    def inactive(t,x,late,g):
        def got(f):
            def extracted(_,data):
                eq0,_,cases0=split(data,3)
                term=D.data(eq0)[0]
                cut0=hyp(LT(term,suc(N)))
                le=left(eq0,D.from_succ(term,N,cut0))
                return cases(cases0,absurd(late,le,EQ(x,Z)),hyp(EQ(x,Z)))
            return get(f,a,extracted)
        return unbind(g,got)
    def backwards(t,lt,s,ls,gs,r,lr,gr,out,fn):
        def got(f):
            def value(ly,gy):
                p0=inst(step,t,lt)
                p0=use(inst(p0,s,inB(ls)),f)
                p0=use(inst(p0,out,ly),gy)
                p0=use(inst(p0,r,inB(lr)),pull_w(gr,t,r))
                eq0=pair(bind(gy),p0)
                return give(Bex(out,D0,eq0.f),out,outB(ly),eq0)
            return get(at(total,t),out,value)
        return get(unbind(gs,got),out,lambda ly,data:fn(ly,*split(data)))
    def pull_w(g,t,r):return cut(g,pull(weight(t,r)))
    def uniqueness(t):return Ball(x,D0,Ball(y,D0,chain(graph(t,x),graph(t,y),EQ(x,y))))
    ly=hyp(LT(y,D0))
    def unique(t,proof):
        gx,gy=hyp(graph(t,x)),hyp(graph(t,y))
        return intro_all([(x,D0),(y,D0)],intros([gx.f,gy.f],proof(gx,gy)))
    def init(gx,gy):
        return trans(use(inst(base,x,lx),gx),flip(use(inst(base,y,ly),gy)))
    init0=unique(Z,init)
    prior=hyp(uniqueness(t))
    def advance(gx,gy):
        def yes(lt):
            def with_w(lr,gr):
                def with_x(ld,gd,cx):
                    def with_y(le,ge,cy):
                        eq0=apply(apply_all(prior,(d,ld),(e,le)),gd,ge)
                        return combine(cx,lift(eq0,lambda z:add(z,r)),flip(cy))
                    return backwards(t,lt,y,ly,gy,r,lr,gr,e,with_y)
                return backwards(t,lt,x,lx,gx,r,lr,gr,d,with_x)
            return get(at(wt,t),r,with_w)
        def no(nt):
            late=le_lt(nt,at(D.gt,t))
            return trans(inactive(suc(t),x,late,gx),flip(inactive(suc(t),y,late,gy)))
        return decide(LT(t,N),yes,no)
    uniq=induction(t,prior.f,init0,unique(suc(t),advance))
    lt=hyp(LT(t,N))
    s0=hyp(graph(suc(t),p))
    lq=hyp(LT(q,D0))
    q0=hyp(graph(t,q))
    lr=hyp(LT(r,D0))
    wr=hyp(translate(weight(t,r)))
    def set_value(ld,gd,eq0):
        same=apply(apply_all(at(uniq,t),(d,ld),(q,lq)),gd,q0)
        return trans(eq0,lift(same,lambda z:add(z,r)))
    successor=gen(t,intros([lt.f],gen(p,intros([lp.f,s0.f],gen(q,intros([lq.f,q0.f],
        gen(r,intros([lr.f,wr.f],backwards(t,lt,p,lp,s0,r,lr,wr,d,set_value)))))))))
    th=intros(out_inputs,pack(exist,limit,uniq,base,successor))
    def mk(op,*args):
        return graph(args[5],args[6]) if op=='G' else W.syntax(op,*args)
    result=rule(mk,sub,H,D0,U0,b0,N,K,j,k,translate(weight(j,k)),depth)
    # Alpha conversion of the three premises exposed by the original template.
    def align(p,g):
        if p.f==g:return p
        f=p.f
        if f<0:return prove_by_contra(-g,p,align(hyp(-g),-f))
        op,i,j=W.expr[f]
        o,x1,y1=W.expr[g]
        assert op==o and g>0
        if op=='E':return unpack(p,x1,lambda v:choose(g,x1,align(v,y1)))
        assert op=='|'
        def place(i,t,z):
            a=align(hyp(i),t)
            return Fact(g,a.ctx,line('or',line('w',a.n,z),x1,y1))
        return cases(p,place(i,x1,y1),place(j,y1,x1))
    return gens([H,D0,U0,b0,N,K,*ys],align(th,result)),graph


def main(depth):
    fs.weight=R
    tw.init('certs/narrow/sealed.lk',fs.weight)
    for name in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        setattr(fs,name,getattr(tw,name))
    raw=fs.close(*fs.sum_proof(depth),depth)
    result,_=closure(raw,R,[],vs(3100,4),depth)
    W.finish(result)
    print('sealed',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
