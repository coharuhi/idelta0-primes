"""Reconstruct the renamed binary polynomial graphs and the indexed XOR law."""
from audit_residue_field import Polynomials,Syntax
from functools import lru_cache
import sys


def renamed(a,f):
    ids=dict(zip([2611,2630,2631,2640,3832,3840,3841,2750,2770,2890],
                 [3961,3962,3963,3964,3965,3966,3967,3968,3969,3972]))
    @lru_cache(None)
    def visit(k):
        if k<0:return -visit(-k)
        op,*xs=a.nodes[k]
        if op=='v':return a.mk('v',ids.get(xs[0],xs[0]))
        return a.mk(op,*map(visit,xs))
    return visit(f)


def statement(a):
    p,v=a.variables(3880,2)
    f,=a.variables(3973,1)
    poly=Polynomials(a,f,p)
    gs=[poly.bits.place(v,p),a.lt(a.one,p),a.le(p,f),a.lt(f,a.double(p)),poly.irreducible(f)]
    return renamed(a,a.close([p,v,f],gs,a.both(poly.axioms(),poly.xor(v))))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==statement(a)
    print('The quotient satisfies both field conditions in the indexed digit convention.')
