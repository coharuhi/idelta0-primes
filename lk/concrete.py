"""Specialize the entire WPHP derivation at the arithmetic prime routing predicate."""
from pathlib import Path
import sys
import write as W, emit_lk, inst
from functools import cache
import scale_full as scale
root=Path(__file__).resolve().parent
def permutation():
    # Keep every binder of the log graph away from the original derivation.
    old=[240,241,242,243,280,281,1260,1261,1262,1263,1264,2111,2121,2122,2123,2124,2142,2143,2144,3502]
    selected=[v for v in scale.unused() if 2650<v<3290][:len(old)]
    assert len(old)==len(selected)
    swaps={**dict(zip(old,selected)),**dict(zip(selected,old))}
    return lambda v:swaps.get(v,v)
def logarithm():
    perm=permutation()
    ids=[0]
    def remap(i):return ids[i] if i>0 else -ids[-i]
    for line in (root/'certs/log_total_full.goal').read_text().splitlines():
        op,*fields=line.split()
        args=list(map(int,fields))
        if op=='goal':
            f=remap(args[0])
            break
        ids.append(W.V(perm(args[0])) if op=='v' else W.syntax(op,*map(remap,args)))
    # forall x, 0<x -> exists k<x, L(x,k) and uniqueness.
    body=-W.expr[-f][2]
    some=W.expr[body][2]
    data=-W.expr[-W.expr[some][2]][2]
    template=-W.expr[-data][1]
    x,k=map(W.V,[1310,1311])
    assert W.masks[abs(template)]==W.masks[x]|W.masks[k]
    @cache
    def read(t,v):
        # Simultaneous substitution through fresh placeholders.
        i,r=W.V(4010),W.V(4011)
        if W.masks[t]&W.masks[r]:raise ValueError('reserved log variable')
        return W.sub(W.sub(W.sub(W.sub(template,x,i),k,r),i,t),r,v)
    return read
def build(path,source=None):
    W.run(str(path))
    W.masks=scale.Sharing(W.masks)
    W.subst_lemma=cache(W.subst_lemma)
    import routing
    log=logarithm()
    import slots
    slots.R=log
    pars=routing.parameters()
    @cache
    def rel(t,v):return routing.graph(*pars,t,v)
    goal=scale.prove(3,source,rel)
    goal=W.gens(pars,goal)
    if source is not None:
        assert goal.f==routing.instance()
    return emit_lk.finish(str(path),goal)
if __name__=='__main__':
    sys.setrecursionlimit(50000)
    build(*map(Path,sys.argv[1:]))

