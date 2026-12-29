"""Leave the edge hypothesis outside the quantifier over the rank.
Each specialization uses two weakenings, a conjunction, an existential
and a cut. The standing identity of the next rank is used on both sides.
"""
from leanless.orbit.reply import *
from leanless.orbit import reply as rw0, spine


def contextual(lemma,z,x):
    r=V(7320)
    e=edge(z,x)
    result=gen(r,use(at(lemma,r),hyp(e)))
    assert result.ctx=={e}
    return result


def base_laws():
    grow,hold,into=a.laws()
    z,x=V(7047),V(7046)
    return (contextual(shift_law(z,x,into,grow),z,x),
            contextual(shift_law(x,z,into,grow),x,z),grow)


def plug(lemma,bound,z,x,raw,norm,steps):
    assert norm==raw and not steps
    d=a.condition(z,raw)
    k=a.condition(x,bound)
    _,r,neg=W.expr[-lemma.f]
    if not lemma.ctx: # The last, non-growing transition.
        lemma=contextual(lemma,z,x)
        _,r,neg=W.expr[-lemma.f]
    assert lemma.ctx=={edge(z,x)}
    left=W.line('w',identity(d),k)
    right=W.line('w',identity(k),-d)
    n=W.line('and',left,right,d,-k)
    return W.line('cut',lemma.n,W.line('ex',n,r,neg,bound),lemma.f)


def progress(k,previous,laws,z=None):
    x,u,v,refs,bound=previous
    if z is None:z=V(7046+((k+1)%2))
    t0=V(7046+((k+1)%2))
    law=laws[k%2]
    if z!=t0:
        ref=gen(t0,intro(edge(t0,x),law))
        law=use(at(ref,z),hyp(edge(z,x)))
    return lift_move(z,x,binder(k),binder(k-1),u,v,refs,bound,law)


def build(n,checkpoint=0):
    global last_identity
    old=rw0.plug,rw0.base_laws,rw0.progress
    rw0.plug,rw0.base_laws,rw0.progress=plug,base_laws,progress
    try:
        result=spine.build(n,4*checkpoint)
        last_identity=spine.last_identity
        return result
    finally:
        rw0.plug,rw0.base_laws,rw0.progress=old

if __name__=='__main__':
    import sys
    from leanless.orbit import packed
    packed.install()
    depth=int(sys.argv[2])
    t.init(sys.argv[1],R)
    for key in ["h","B","U","b","K","N","params","Q","S","T","V0","q","a","w","aliases","Z","O"]:
        setattr(fs,key,getattr(t,key))
    fs.build=build
    fs.weight=R
    p=fs.close(*fs.sum_proof(depth),depth)
    print('finished',W.total_lines,len(W.expr),flush=True)
    W.out.name=sys.argv[1]
    W.finish(p)
