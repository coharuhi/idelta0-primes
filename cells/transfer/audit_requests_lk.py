"""Reconstruct the unchanged missed-prefix statement for a partial reader."""
from audit_xor_shift import Binary
from audit import Syntax
from pathlib import Path
import sys


def audit(file):
    here=Path(__file__).resolve().parent
    a=Syntax()
    target=a.read(file)
    assert Path(file).read_bytes()==(here/'inputs/reader.goal').read_bytes()
    N,L=a.variables(400,2)
    b=a.variables(508,1)[0]
    c,h,u,v,p,j,w=a.variables(402,7)
    dy=Binary(a).dy
    more=a.inc(L)
    def slot(q,k,x):return a.rel(a.add(a.mul(k,N),q),x)
    unique=a.close([],[slot(c,h,u),slot(c,h,v)],a.eq(u,v))
    fun=a.every(c,N,a.every(h,more,a.imp(dy(h),a.every(u,N,a.every(v,N,unique)))))
    copy=a.imp(slot(c,j,w),slot(p,j,w))
    kept=a.every(j,h,a.imp(dy(j),a.every(w,N,copy)))
    failed=-a.some(p,N,a.both(slot(p,h,u),kept))
    miss=a.some(c,N,a.some(h,more,a.both(dy(h),a.some(u,N,failed))))
    current=target
    for name in (N,L,b):
        op,t,r=a.nodes[-current]
        assert op=='E' and t==name
        current=-r
    assert a.bounded[abs(current)]
    for _ in range(4):current=a.nodes[current][2]
    log=-a.nodes[current][1]
    X,H=a.variables(1900,2)
    ref=a.read(here.parent/'Two-ranks/proofs/log_total_full.goal')
    a.log(ref,a.change(log,{N:X,b:H}))
    guards=[a.lt(a.one,N),a.lt(a.one,L),dy(L),dy(N),log,a.lt(b,L),fun]
    assert target==a.close([N,L,b],guards,miss),'wrong missed-prefix goal'
    print('Same missed edit, dyadic slots, partial functionality and preservation of earlier entries.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    audit(sys.argv[1])
