"""A single changed bit on a selected mask. The list and the row are
allowed different lengths, with separate error budgets.
"""
import sampling as S
from sampling import *


def prove(path):
    L.setup_local(path)
    S.j,S.Z,S.O,S.B=L.j,W.Z,W.O,L.B
    j,Z,O,B=S.j,S.Z,S.O,S.B
    P0,N,T0,D0,D1,K,C,U,V,x,y=vs(490,11)
    S.T0,S.D0=T0,D0
    S.L.record=record
    pins.B=L.B
    pos=hyp(LT(Z,N))
    allowance=add(twice(twice(prod(N,T0,D0))),twice(prod(P0,D1)))
    budget=hyp(LE(prod(K,allowance),mul(N,C)))
    h0,shift=S.shifts()
    h1,free=S.freed(shift)
    S.D0=D1
    h2,rows=S.row_scores()
    ls=given([LT(a,B) for a in [U,V,x,y]])
    r1,r2=given([record(N,1,[U,V,x,y]),record(P0,2,[x,y])])
    high=read(free,N,[U,V,x,y],ls,r1)
    low=read(rows,P0,[x,y],ls[2:],r2)
    lhs,rhs=mul(K,U),add(mul(K,V),C)
    claim=cancel_times(pos,L.derive(mul(N,lhs),mul(N,rhs),P.scale(K,high),P.scale(K,low),budget))
    hs=[pos.f,budget.f,*h0,*h1,*h2,*(l.f for l in ls),r1.f,r2.f]
    result=gens([P0,N,T0,D0,D1,B,K,C,U,V,x,y],intros(hs,claim))
    finish(result)
    print("raw mask comparison",W.proofs)


if __name__=='__main__':prove(sys.argv[1])
