"""One expansion for different weights. Uses ordinary quantifier rules and cuts only."""
from pathlib import Path
from functools import cache
import sys
import write as W
from common import *
from repeated.instantiate import prove
from proof.library.wide_schema import rule


def bit(test,r):
    return AND(IF(test,EQ(r,W.O)),IF(-test,EQ(r,W.Z)))


def weight(j,a,t,r):
    return AND(IF(EQ(j,W.Z),bit(EQ(t,a),r)),IF(-EQ(j,W.Z),bit(LT(t,a),r)))


def specialize(j,a,p,depth):
    """Produce the exact prefix theorem for an ordinary weight using the shared graph."""
    z=EQ(j,W.Z)
    branch=(j==W.O)
    if branch:
        zero=hyp(z)
        nz=prove_by_contra(z,rw(zero,lambda u:LT(W.Z,u),pa(6)),pa(15,W.Z))
    else:
        nz=refl(W.Z)
    assert nz.f==(-z if branch else z)
    def matches(u,v):
        if u>0 or W.expr[-u][0]!='|':return False
        _,x,y=W.expr[-u]
        pos,neg=-x,-y
        return pos>0 and neg>0 and W.expr[pos][0]=='|' and W.expr[neg][0]=='|' and \
            W.expr[pos][1]==-z and W.expr[neg][1]==z and W.expr[neg if branch else pos][2]==v
    def move(q,dst):
        f=q.f
        if f==dst:return q
        if matches(f,dst):
            return use(proj(q,branch),nz)
        if matches(dst,f):
            impossible=intro(-nz.f,absurd(nz,hyp(-nz.f),W.expr[-W.expr[-dst][1+int(not branch)]][2]))
            ok=intro(nz.f,q)
            return pair(impossible,ok) if branch else pair(ok,impossible)
        if matches(-dst,-f) or matches(-f,-dst):
            return prove_by_contra(-dst,q,move(hyp(-dst),-f))
        op,x,y=W.expr[abs(f)]
        other,a0,b0=W.expr[abs(dst)]
        assert op==other and f*dst>0,(show(f),show(dst))
        if op=='|':
            if f<0:
                return pair(move(proj(q,0),-a0),move(proj(q,1),-b0))
            def to_or(r,index):
                item=move(r,(a0,b0)[index])
                return Fact(dst,item.ctx,line('or',line('w',item.n,(b0,a0)[index]),a0,b0))
            return cases(q,to_or(hyp(x),0),to_or(hyp(y),1))
        assert op=='E'
        if f>0:return unpack(q,a0,lambda r:choose(dst,a0,move(r,b0)))
        return gen(a0,move(at(q,a0),-b0))
    h,B,U,b,N,K=xs=list(map(V,(480,500,481,482,537,534)))
    t,r=V(1760),V(1761)
    v=bit((LT if branch else EQ)(t,a),r)
    source=at(p,j,a,*xs)
    # Collect the live graph atoms, keeping all graph bodies literal.
    u=source.f
    for _ in range(11):u=W.expr[u][2]
    all_times=-W.expr[-u][1]
    _,time,inside=W.expr[-all_times]
    _,value,body=W.expr[-inside]
    graph=-W.expr[-body][2]
    def mk(op,*args):
        if op!='G':return syntax(op,*args)
        return sub(sub(graph,time,args[5]),value,args[6])
    dst=rule(mk,sub,h,B,U,b,N,K,t,r,v,depth)
    return gens([a,*xs],move(source,dst))


def main(depth):
    j,a=map(V,[4094,4095])
    raw=prove(Path('certs/program/steps.txt'),depth,lambda t,r:weight(j,a,t,r),lambda i:i)
    print('expansion',W.proofs,show(raw.f,10),flush=True)
    universal=gens([j,a],raw)
    first=specialize(W.Z,a,universal,depth)
    second=specialize(W.O,a,universal,depth)
    W.finish(pair(first,second))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    W.subst_lemma=cache(W.subst_lemma)
    W.run('certs/narrow/dispatch.lk')
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
