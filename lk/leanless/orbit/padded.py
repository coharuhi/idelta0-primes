"""An assumption-free prefix count at the binary length of n+1.
Only arithmetic and the binary predicate R appear in the proof text.
"""
from leanless.orbit.logspace import *


def build(short=False):
    start('padded')
    W.out.name=path('padded')
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    jump=apply(specialize.copy('jump',log,directory=ROOT),total,laws)
    stats('logarithmic padding')
    counts=specialize.copy('count',R,directory=ROOT)
    stats('fixed graph')
    n,a,j,H,u,B,m,N=vs(1970,8)
    Y=V(1978) if short else squares(twice(suc(n)),512)
    def extend(lj,lh,entry):
        read,pos,large,high,small=split(entry,5)
        raw=apply(at(counts,Y,H,a),pos,large,high)
        def shorten(lu,lb,lm,data):
            inside,one,allN=split(data,3)
            need=hyp(LE(N,length_bound(suc(j),short)))
            sums=gen(N,intro(need.f,law(allN,N,le_le(need,length_mono(small,short)))))
            # No room, logarithm or size hypothesis remains.
            core=pack(read,large,inside,one,sums)
            box=[(j,suc(n)),(H,Y),(u,H),(B,Y),(m,suc(B))]
            return put(some(box,core.f),[(j,lj),(H,lh),(u,lu),(B,lb),(m,lm)],core)
        return wrap_ex(raw,[u,B,m],shorten)
    if short:
        def witness(body):
            section=gen(a,wrap_ex(body,[j,H],extend))
            return choose(E(Y,section.f),Y,section)
        finish(gen(n,unpack(at(jump,n),Y,witness)))
    else:
        out=wrap_ex(at(jump,n),[j,H],extend)
        finish(gens([n,a],out))


if __name__=='__main__':
    packed.install()
    import sys
    build('--short' in sys.argv)
