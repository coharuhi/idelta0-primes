"""Shorter proof of a counter. Insert a single explicit length guard two
layers from the top. Then obtain the identity sequent of the guarded tail
from the two implications already derived. No full descent for identity.
"""
from common import *
from leanless import tower as t, fastsum as fs


def finish(chi,psi,bound,refs,law):
    # refs[0] is -d,-chi,psi. refs[1] is -d,-psi,chi.
    d=LE(t.Q,bound)
    V=AND(d,psi)
    def join(a,b,f):
        return W.line('c',W.line('cut',a,b,f),-d)
    def chain3(a,b,c,f,g):return join(join(a,b,f),c,g)
    idem=join(refs[1],refs[0],chi)     # -d,-psi,psi
    forward=W.line('or',W.line('w',idem,-d),-d,-psi)   # -d,-V,psi
    back=W.line('and',W.line('w',identity(d),-psi),idem,d,psi) # -d,-psi,V
    W.identities[abs(V)]=W.line('or',back,-d,-psi)
    # The guard is used now in place of a separate identity derivation.
    pos,eq=split(hyp(t.guard))
    less=le_le(D.factor(pos,t.q),left(eq,hyp(d)))
    assert less.f==LE(t.q,bound) and less.ctx=={t.guard,d}
    x=t.V(36)
    inner=W.line('eq',x,t.Q,t.q,LT(bound,x))
    child=t.up(V)
    (a,b),out=t.push(child,chi,V,psi,(forward,back),bound,(d,less.n),inner)
    assert out==d
    # child -> chi -> psi -> V; V -> psi -> chi -> child
    one=chain3(a,refs[0],back,chi,psi)
    two=chain3(forward,refs[1],b,psi,chi)
    top,size,steps=t.advance(child,V,bound,(one,two),law)
    return top,child,size,steps




def build(n,checkpoint=0):
    if n<4:return t.build(n,checkpoint)
    u=t.up(t.small)
    v=t.small
    bound=t.O
    law=t.guard_law()
    refs=t.start(u)
    for k in range(1,n-1):
        v0=u
        u,bound,refs=t.advance(u,v,bound,refs,law)
        v=v0
        if checkpoint and k%checkpoint==0:
            print('guarded layer',k,'inferences',W.total_lines,'symbols',len(W.expr),flush=True)
            fixed=(law,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div)
            keep=[*fixed,t.fact(u,refs[0]),t.fact(v,refs[1])]
            law,D.pred,D.last,D.gt,D.zgt,D.DISC,D.div,x,y=W.checkpoint(keep,[t.pre])
            refs=x.n,y.n
            W.sub.cache_clear()
            W.subst_lemma.cache_clear()
    return finish(u,v,bound,refs,law)


if __name__=='__main__':
    import sys
    from leanless.orbit import packed
    packed.install()
    fs.build=build
    fs.weight=R
    t.init(sys.argv[1],R)
    for key in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        setattr(fs,key,getattr(t,key))
    depth=int(sys.argv[2])
    goal=fs.close(*fs.sum_proof(depth),depth)
    print('finished',W.total_lines,len(W.expr),flush=True)
    W.out.name=sys.argv[1]
    W.finish(goal)
