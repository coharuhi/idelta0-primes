"""Compress a fixed number of squaring steps using ordinary cuts.
A chain for 2^k squarings is obtained by composing the preceding chain twice.
"""
import sys
import write as W
from common import V,gens,intro,at,hyp,mul,use


def binary_steps(start,step,z,x,depth):
    if type(depth)!=int or depth<1:raise ValueError(depth)
    u,v=V(2670),V(2671)
    su,sv=mul(u,u),mul(mul(v,v),mul(v,v))
    proof=start
    remaining=depth
    length=1
    while True:
        if remaining&1:
            proof=use(at(step,z,x),proof)
            for _ in range(length):z,x=mul(z,z),mul(mul(x,x),mul(x,x))
        remaining>>=1
        if not remaining:return proof,z,x
        # The premise of each implication is the availability predicate.
        one=at(step,u,v)
        old=-W.expr[one.f][1]
        first=use(one,hyp(old))
        twice=use(at(step,su,sv),first)
        step=gens([u,v],intro(old,twice))
        su,sv=W.sub(su,u,su),W.sub(sv,v,sv)
        length*=2


if __name__=='__main__':
    from leanless import rel
    sys.setrecursionlimit(100000)
    rel.finish(int(sys.argv[1]) if len(sys.argv)>1 else 2048,compressed=True)
