"""One fixed bounded formula at every interval size, with a proof of stabilization."""
from functools import cache
from pathlib import Path
import sys
import time
from common import *
from repeated import graph as G
import flat


def vs(i,n):
    return list(map(V,range(i,i+n)))


def let(x,t,f):
    return Bex(x,suc(t),AND(EQ(x,t),f))


def init(path,weight):
    global h,B,U,b,K,N,params,Q,S,T,V0,q,a,w,aliases,local,bank,Z,O,small,gate,pre,guard
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    Z,O=W.Z,W.O
    h,B,U,b,K=params=list(map(V,[480,500,481,482,534]))
    N=V(537)
    Q,S,T,V0,q,a,w=vs(20,7)
    bank=[*vs(30,4),a,V0]
    aliases={k:W.expr[t][1] for k,t in zip((2998,2999,3000,3001,3800,3003),bank)}
    local=list(map(V,[240,241,242,280,281,45,283,44,55]))
    small=G.seed(S,V0,T,weight(S,V0))
    gate=LT(O,Q)
    guard=AND(LT(Z,h),EQ(Q,mul(h,q)))
    pre=IF(-gate,small)


def alias(inner):
    return let(Q,q,let(S,a,let(w,T,let(T,w,inner))))


def layer(child):
    return G.layer(local,bank,h,B,U,b,q,S,V0,child)


def up(inner):
    tape=layer(alias(inner))
    return AND(pre,IF(gate,Bex(q,suc(Q),AND(guard,tape))))


def graph(body,l,s,t,v):
    # Intermediate names are disjoint from the graph's bound variables.
    for x,u in zip((Q,S,T,V0),(l,s,t,v)):
        body=sub(body,x,u)
    return body


def start(p):
    """Old and new seeds agree at lengths <= 1."""
    d=hyp(LE(Q,O))
    f=hyp(p)
    g=hyp(small)
    new=pair(intro(d.f,g),intro(gate,absurd(d,hyp(gate),W.expr[W.expr[-p][2]*-1][2])))
    old=use(proj(f,0),d)
    return old.n,weak(new,{d.f}).n


def guard_law():
    r=V(35)
    d=hyp(LE(Q,mul(h,r)))
    pos,e=split(hyp(guard))
    less=cancel_times(pos,left(e,d))
    return gen(r,intros([guard,d.f],less))


def exchange(lemma,t,f,g,k):
    """Specialize forall r. f -> g -> k in sequent form (-f,-g,k)."""
    _,r,neg=W.expr[-lemma.f]
    y=IF(g,k)
    inner=line('and',line('w',identity(g),k),line('w',identity(k),-g),g,-k)
    outer=line('and',line('w',line('w',identity(f),-g),k),line('w',inner,-f),f,-y)
    return line('cut',lemma.n,line('ex',outer,r,neg,t),lemma.f)


def normalized(bound):
    """Return canonical successor length and a list of forward reassociations."""
    z=h
    out=[]
    while bound!=O and W.expr[bound][1]==z:
        _,_,r=W.expr[bound]
        out.append((z,r))
        z=mul(z,z)
        bound=r
    return mul(z,bound),out


def convert(n,steps):
    # Rewrite a positive LT(old,Q) in the sequent to LT(new,Q).
    for z,r in steps:
        x=V(36)
        src=mul(z,mul(z,r))
        dst=mul(mul(z,z),r)
        # pa(11) has the orientation dst=src. Use a negative literal.
        e=pa(11,z,z,r)
        raw=line('eq',x,dst,src,-LT(x,Q))
        n=line('cut',n,line('cut',e.n,raw,e.f),LT(src,Q))
    return n


def lift_pair(old,new,oldg,newg,refs,drop):
    """If the last two sequents compare u,v, lift through AND(drop,...).
    The supplied sequent gives -drop,-newg,oldg.
    """
    cond,via=drop
    def one(n,u,v):
        b=line('cut',via,n,oldg)
        a=line('w',line('w',identity(cond),-newg),-u)
        return line('or',line('and',a,b,cond,v),-cond,-u)
    return one(refs[0],old,new),one(refs[1],new,old)


def widen(f,g,d,refs):
    """Lift both directions of f <-> g under a single unchanged disjunct."""
    def go(n,x,y):
        a,b=W.expr[x][1:]
        l,r=W.expr[y][1:]
        if a==l:
            x1=line('or',line('w',line('w',identity(a),-d),r),l,r)
            x2=line('or',line('w',n,l),l,r)
        else:
            assert b==r
            x1=line('or',line('w',n,r),l,r)
            x2=line('or',line('w',line('w',identity(b),-d),l),l,r)
        return line('and',x1,x2,-a,-b)
    return go(refs[0],f,g),go(refs[1],g,f)


def push(f,g,stop1,stop2,refs,bound,via,inner):
    """Traverse just the changed spine, once. Signed syntax reverses comparison."""
    if (f,g)==(stop1,stop2):
        return refs,LE(Q,bound)
    if (f,g)==(-stop1,-stop2):return refs[::-1],LE(Q,bound)
    if f<0:
        (x,y),d=push(-f,-g,stop1,stop2,refs,bound,via,inner)
        return (y,x),d
    op,u,v=W.expr[f]
    _,i,j=W.expr[g]
    if op=='E':
        (x,y),d=push(v,j,stop1,stop2,refs,bound,via,inner)
        x=line('all',line('ex',x,u,j,u),u,-v,u)
        y=line('all',line('ex',y,u,v,u),u,-j,u)
        return (x,y),d
    assert op=='|' and ((i==u) != (j==v)),(show(f),show(g))
    s,t=(v,j) if i==u else (u,i)
    (x,y),d=push(s,t,stop1,stop2,refs,bound,via,inner)
    if i==u and -u in (EQ(Q,q),guard):
        if -u==EQ(Q,q):dg,pr=LE(q,bound),inner
        elif isinstance(via,tuple):dg,pr=via  # stationary bound at the final guard
        else:dg,pr=LE(Q,mul(h,bound)),via
        p0,p1=lift_pair(-s,-t,d,dg,(y,x),(-u,pr))
        return (p1,p0),dg
    return widen(f,g,d,(x,y)),d


def advance(u,v,bound,refs,law):
    g=LE(Q,mul(h,bound))
    via=exchange(law,bound,guard,g,LE(q,bound))
    x=V(36)
    # Q=q, q<=bound |- Q<=bound
    inner=line('eq',x,Q,q,LT(bound,x))
    outer=up(u)
    (one,two),d=push(outer,u,u,v,refs,bound,via,inner)
    assert d==g
    nextb,steps=normalized(bound)
    return outer,nextb,(convert(one,steps),convert(two,steps))


def build(n,checkpoint=0):
    u=up(small)
    v=small
    bound=O
    law=guard_law()
    refs=start(u)
    for k in range(1,n):
        v0=u
        u,bound,refs=advance(u,v,bound,refs,law)
        v=v0
        if checkpoint:identity(u)
        if checkpoint and k%checkpoint==0:
            print('layer',k,'inferences',W.total_lines,'symbols',len(W.expr),flush=True)
            fixed=(law,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div)
            keep=[*fixed,fact(u,refs[0]),fact(v,refs[1])]
            law,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div,x,y=W.checkpoint(keep,[u,v])
            refs=x.n,y.n
            W.sub.cache_clear()
            W.subst_lemma.cache_clear()
    return u,v,bound,refs


def test(depth):
    init('certs/narrow/stable.lk',R)
    u,v,d,(x,y)=build(1<<depth,1024)
    le=LE(Q,d)
    f=Fact(v,frozenset([le,u]),x)
    g=Fact(u,frozenset([le,v]),y)
    out=intro(le,pair(intro(u,f),intro(v,g)))
    W.finish(gens([h,B,U,b,Q,S,T,V0],out))
    print('stable',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    test(int(sys.argv[1]) if len(sys.argv)>1 else 2)
