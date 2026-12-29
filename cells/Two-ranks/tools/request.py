"""An ordinary first-order proof of the truth-request translation.

Input: a bounded formula with any number of binary R calls, represented by
the single primitive predicate. Output graph for its truth bit: just one
positive call of the graph of R. Also emit the proof of the equivalence.
"""
import sys
from itertools import count
from pathlib import Path
from functools import lru_cache
from common import *
from leanless.tiny import some, many, ors, decide
from graph import graph as readgraph

def iff(a,b):return AND(IF(a,b),IF(b,a))
def bit(x):return LT(W.Z,x)
def two():return suc(W.O)
def truth(k):return pa(6) if k else pa(15,W.Z)
def unsign(f,k):return f if k else -f

def forward(l,p):return use(proj(l,0),p)
def backward(l,p):return use(proj(l,1),p)

def swap(l):
    return pair(proj(l,1),proj(l,0))

def iffproof(a,b,ab,ba):
    assert ab.f==b and ba.f==a
    return pair(intro(a,ab),intro(b,ba))

def refliff(f):
    return iffproof(f,f,hyp(f),hyp(f))

def bytruth(p,q):
    # Prove a<->b when a and b are true together or false together.
    if p.f>0 and W.expr[p.f][0]=='<':
        return pair(intro(p.f,q),intro(q.f,p))
    return pair(intro(-p.f,absurd(p,hyp(-p.f),-q.f)),intro(-q.f,absurd(q,hyp(-q.f),-p.f)))

def sides(l):
    a,b=split(l)
    return -W.expr[a.f][1],W.expr[a.f][2]

def change_sign(l):
    x,y=sides(l)
    return iffproof(-x,-y,prove_by_contra(y,backward(l,hyp(y)),hyp(-x)),
                             prove_by_contra(x,forward(l,hyp(x)),hyp(-y)))

def join(l,m):
    x,y=sides(l)
    v,w=sides(m)
    assert y==v
    return iffproof(x,w,forward(m,forward(l,hyp(x))),backward(l,backward(m,hyp(w))))

def join_or(l,m):
    x,y=sides(l)
    u,v=sides(m)
    a=OR(x,u)
    b=OR(y,v)
    yes=cases(hyp(a),ors(forward(l,hyp(x)),v),ors(forward(m,hyp(u)),y,False))
    no=cases(hyp(b),ors(backward(l,hyp(y)),u),ors(backward(m,hyp(v)),x,False))
    return iffproof(a,b,yes,no)

def choosebit(e,f):
    want=Bex(e,two(),iff(bit(e),f))
    def put(k,x,p):
        t=at(D.gt,W.O)
        if not k:t=lt_trans(pa(6),t)
        return give(want,x,t,bytruth(truth(k),p))
    return decide(f,lambda p:put(1,W.O,p),lambda p:put(0,W.Z,p))


def withbits(p,seq):
    # Discharge each bit equivalence in the hypotheses of p by choosing
    # a truth value first and then using it as existential witness.
    for e,f in reversed(seq):
        want=Bex(e,two(),p.f)
        def take(b,d):
            return give(want,e,b,cut(d,p))
        p=get(choosebit(e,f),e,take)
    return p


def byor(p,l,r):
    _,a,b=W.expr[p.f]
    return cases(p,l(hyp(a)),r(hyp(b)))


def spread(p,branches):
    if len(branches)==1:return branches[0](p)
    return byor(p,branches[0],lambda u:spread(u,branches[1:]))


def union(fs):
    if len(fs)==1:return fs[0]
    return OR(fs[0],union(fs[1:]))


def inject(p,fs,i):
    if len(fs)==1:
        assert p.f==fs[0]
        return p
    if i==0:return ors(p,union(fs[1:]))
    return ors(inject(p,fs[1:],i-1),fs[0],False)


def cover(ts):
    # Strict common bound for an explicit list of terms.
    top=ts[0]
    lim=[pa(15,top)]
    for x in ts[1:]:
        lim=[le_le(v,D.in_sum(top,x)) for v in lim]+[right(pa(3,x,top),D.in_sum(x,top))]
        top=add(top,x)
    return suc(top),[D.bounded_succ(v) for v in lim]


@lru_cache(None)
def hasR(i):
    g=W.expr[abs(i)]
    if g[0]=='R':return True
    if g[0]=='E':return hasR(g[2])
    if g[0]=='|':return hasR(g[1]) or hasR(g[2])
    return False


def checkshape(fields,proof):
    th,back=proof
    assert len(fields)==len(back)
    old=set(iff(b,g) for b,g in fields)
    assert th.ctx<=old,(th.ctx-old,old)
    for (b,g),p in zip(fields,back):
        assert p.f==iff(b,g)
        assert p.ctx<={th.f},(p.ctx,th.f)
    return proof


class Builder:
    def __init__(self,lo=5100):
        self.cursor=count(lo)
        self.n=0
        self.nquant=0
        self.nbool=0
        self.queries=0

    def fresh(self):
        i=next(self.cursor)
        assert i<8120
        return V(i)

    def done(self,ls):
        # The only reference to the oracle inside the output formula.
        self.queries+=1
        u,v,w=self.fresh(),self.fresh(),self.fresh()
        coords=[W.expr[f][1:] for b,f in ls]
        a,ai=cover([c[0] for c in coords])
        d,di=cover([c[1] for c in coords])
        scope=[(u,a),(v,d),(w,two())]
        def hits(U,V0,J):
            return [conj(EQ(U,x),EQ(V0,y),iff(bit(J),c)) for (x,y),(c,_) in zip(coords,ls)]
        active=union(hits(u,v,w))
        def local(i):
            c,f=ls[i]
            x,y=coords[i]
            def usehere(p):
                e,q,t=split(p,3)
                link=join(t,hyp(iff(c,f)))
                same=rw(flip(e),lambda z:R(z,y),hyp(f))
                direct=rw(flip(q),lambda z:R(u,z),same)
                rev=rw(q,lambda z:R(u,z),hyp(R(u,v)))
                rev=rw(e,lambda z:R(z,y),rev)
                return join(link,iffproof(f,R(u,v),direct,rev))
            return usehere
        h=spread(hyp(active),[local(i) for i in range(len(ls))])
        out=intro_all(scope,intro(active,h))
        def recover(i):
            c,f=ls[i]
            x,y=coords[i]
            def ans(k,p):
                # If c is true ask the graph for 1, otherwise for 0.
                s=W.O if k else W.Z
                bound=at(D.gt,W.O)
                if not k:bound=lt_trans(pa(6),bound)
                cert=iffproof(bit(s),c,p,truth(k)) if k else iffproof(bit(s),c,
                      absurd(truth(0),hyp(bit(s)),c),absurd(p,hyp(c),bit(s)))
                hit=inject(pack(refl(x),refl(y),cert),hits(x,y,s),i)
                verified=use(many(hyp(out.f),(x,ai[i]),(y,di[i]),(s,bound)),hit)
                return join(swap(cert),verified)
            return decide(c,lambda p:ans(1,p),lambda p:ans(0,p))
        return out,[recover(i) for i in range(len(ls))]

    def disjunction(self,ctrl,f,rest):
        self.nbool+=1
        _,p,q=W.expr[f]
        seq=[(self.fresh(),z) for z in [p,q] if hasR(z)]
        small=[(bit(e),z) for e,z in seq]
        child,back=self.batch(small+rest)
        def connector(ls):
            it=iter(ls)
            return join_or(*[next(it) if hasR(z) else refliff(z) for z in (p,q)])
        raw=connector([hyp(iff(b,g)) for b,g in small])
        gate=join(hyp(iff(ctrl,f)),swap(raw))
        r=withbits(pair(gate,child),seq)
        def unpack_gates(fn):
            return wrap_ex(hyp(r.f),[e for e,z in seq],lambda *ps:fn(*split(ps[-1])))
        def both(p,q):
            return join(p,connector([cut(q,l) for l in back[:len(small)]]))
        ys=[unpack_gates(both)]
        for proof in back[len(small):]:
            ys.append(unpack_gates(lambda p,q:cut(q,proof)))
        return r,ys

    def batch(self,ls):
        self.n+=1
        i=next((k for k,(_,g) in enumerate(ls) if g<0 or W.expr[g][0]!='R'),None)
        if i is None:return checkshape(ls,self.done(ls))
        if i:
            a,b=self.batch([ls[i]]+ls[:i]+ls[i+1:])
            b.insert(i,b.pop(0))
            return checkshape(ls,(a,b))
        (c,f),*rest=ls
        if f<0:
            s,v=self.batch([(-c,-f)]+rest)
            s=cut(change_sign(hyp(iff(c,f))),s)
            return checkshape(ls,(s,[change_sign(v[0])]+v[1:]))
        if W.expr[f][0]=='|':return checkshape(ls,self.disjunction(c,f,rest))
        assert W.expr[f][0]=='E'
        return checkshape(ls,self.quantifier(c,f,rest))

    def quantifier(self,c,f,rest):
        self.nquant+=1
        _,old,raw=W.expr[f]
        assert raw<0
        test,body=[-i for i in W.expr[-raw][1:]]
        op,j,t=W.expr[test]
        assert op=='<' and old==j
        x,w,e=self.fresh(),self.fresh(),self.fresh()
        new=W.sub(body,old,x)
        inner,back=self.batch([(bit(e),new)]+rest)
        wt,xt=LT(w,t),LT(x,t)
        gate=AND(IF(c,IF(EQ(x,w),bit(e))),IF(xt,IF(bit(e),c)))
        related=iff(c,f)
        info=hyp(related)
        truthbit=iff(bit(e),new)
        # One witness w for a positive claim. If the claim is negative,
        # w=t is legal. The challenge x=t keeps the domain nonempty.
        atw=W.sub(new,x,w)
        fact0=hyp(IF(c,atw))
        ok_w=hyp(IF(c,wt))
        eq=hyp(EQ(x,w))
        move=cut(use(fact0,hyp(c)),cut(flip(eq),W.subst_lemma(x,new,w,x)))
        left1=intros([c,eq.f],backward(hyp(truthbit),move))
        ev=forward(hyp(truthbit),hyp(bit(e)))
        right1=intros([xt,bit(e)],backward(info,give(f,x,hyp(xt),ev)))
        local=pair(left1,right1)
        assert local.f==gate
        thread=withbits(pair(local,inner),[(e,new)])
        allx=intro_all([(x,suc(t))],thread)
        C=pair(ok_w,allx)
        target=Bex(w,suc(t),C.f)
        def take(b,p):
            result=cut(intro(c,b),cut(intro(c,p),C))
            return give(target,w,lt_trans(b,at(D.gt,t)),result)
        yes=get(forward(info,hyp(c)),w,take)
        no=hyp(-c)
        def inactive(g):return intro(c,absurd(hyp(c),no,g))
        result=cut(inactive(atw),cut(inactive(wt),C))
        # w is fresh throughout the assumptions.
        alt=at(gen(w,result),t)
        negative=give(target,t,at(D.gt,t),alt)
        out=decide(c,lambda _:yes,lambda _:negative)

        def project(p):
            first,all0=split(p)
            xx=LT(x,suc(t))
            def under(_,d):
                checks,subpr=split(d)
                on,off=split(checks)
                bitpr=cut(subpr,back[0])
                return pair(intros([c,eq.f],forward(bitpr,apply(on,hyp(c),eq))),
                      intros([xt,new],apply(off,hyp(xt),backward(bitpr,hyp(new)))))
            pair0=get(inst(all0,x,hyp(xx)),e,under)
            ax=gen(x,intro(xx,pair0))
            inside=use(first,hyp(c))
            atchoice=inst(ax,w,lt_trans(inside,at(D.gt,t)))
            exists=give(f,w,inside,apply(proj(atchoice,0),hyp(c),refl(w)))
            def any0(l,q):
                point=inst(ax,x,lt_trans(l,at(D.gt,t)))
                return apply(proj(point,1),l,q)
            reverse=get(hyp(f),x,any0)
            return iffproof(c,f,exists,reverse)
        oldproof=get(hyp(target),w,lambda _,p:project(p))
        others=[]
        for i in range(len(rest)):
            def relevant(_,p):
                # Rather than substituting a term in the compiled formula,
                # first generalize the implication about this one output.
                gx=LT(x,suc(t))
                source=inst(proj(p,1),x,hyp(gx))
                data=get(source,e,lambda _,q:cut(proj(q,1),back[1+i]))
                return inst(gen(x,intro(gx,data)),W.Z,at(D.zgt,t))
            others.append(get(hyp(target),w,relevant))
        return out,[oldproof,*others]


def size(f):
    stack=[f]
    known={}
    while stack:
        i=stack.pop()
        if i in known:continue
        op,*args=W.expr[abs(i)]
        if op=='v':args=[]
        if any(a not in known for a in args):
            stack.append(i)
            stack.extend(a for a in args if a not in known)
            continue
        kids=[known[a] for a in args]
        known[i]=(int(op=='R')+sum(a for a,_,_ in kids),
                  int(op=='E')+max([b for _,b,_ in kids] or [0]),
                  1+int(i<0)+sum(z for _,_,z in kids))
    return known[f]


def run():
    from leanless.orbit import packed
    packed.install()
    sys.setrecursionlimit(50000)
    setup(sys.argv[1])
    W.out.name=sys.argv[1]
    W.subst_lemma=cache(W.subst_lemma)
    r=Builder()
    u,v,z=V(3777),V(3778),V(3779)
    mark=bit(z)
    examples=[R(u,v),IF(R(u,u),R(v,v)),Bex(v,u,-R(u,v)),
       AND(Bex(v,u,OR(LT(v,u),R(v,v))),Ball(u,v,AND(R(u,u),-R(v,u))))]
    if sys.argv[2].isdecimal():
        f=examples[int(sys.argv[2])]
    else:
        nodes,calls,g=readgraph(sys.argv[2])
        ids=[0]
        def x(a):return (-1 if a<0 else 1)*ids[abs(a)]
        for op,*xs in nodes[1:]:
            ids.append(W.syntax(op,*(xs if op=='v' else map(x,xs))))
        f=x(g)
    print('input',size(f),flush=True)
    data,back=r.batch([(mark,f)])
    assert r.queries==1
    eqv=iffproof(iff(mark,f),data.f,data,back[0])
    print('output',size(data.f),'nodes',r.n,r.nbool,r.nquant,flush=True)
    assert W.masks[abs(f)] | W.masks[z] == W.masks[abs(data.f)]
    final=gens([V(i) for i in range(8192) if W.masks[abs(eqv.f)] & (1<<i)],eqv)
    print('proof',W.total_lines,len(W.expr),flush=True)
    W.finish(final)


if __name__=='__main__':run()
