"""Assemble the matrix selector and the complete orbit contraction."""
from leanless.smooth.rounds import *
from leanless.scale import squares,doublings
from concrete import permutation


def sample_size(u):
    r=suc(u)
    return mul(r,twice(mul(r,r)))


def smooth(A,aux,Q,L,t,u,K,N,supply=None):
    a=Move(A,aux,Q,N)
    s,v=vs(332,2)
    raw=specialize.copy('balance',lambda i,j:a.atom(s,v,i,j),
                        lambda x:x+50 if 320<=x<=321 else (x+2450 if 640<=x<=680 else x),directory=ROOT)
    stats('matrix')
    param=[*aux.pars,Q,L,t,u,u,K,N,A.rows,A.w,A.V]
    if supply is None:
        guards,chosen=open_n(at(raw,*param),21)
    else:
        guards=supply
        chosen=apply(at(raw,*param),*guards)
    have=check(a.pre(),gen(v,intro_all([(s,A.T.size)],chosen)))
    a.decode().move().aligned().combine().step()
    g=Rounds(a).initial().advance().clock()
    out=cut(have,g.all)
    small=le_le(le_le(D.in_sum(A.m,mul(A.r,suc(A.r))),
                         D.in_sum(add(A.m,mul(A.r,suc(A.r))),suc(suc(twice(A.m))))),
             le_le(guards[11],guards[5]))
    out=cut(small,out)
    out=cut(lt_trans(pa(6),guards[10]),out)
    return g,guards,out


def test():
    start('generic')
    X=vs(400,4)
    T=Tape(X)
    n,d,u,V,w=terms=vs(404,5)
    T0=Tape(vs(410,4))
    Q,L,t,K,N=tail=vs(414,5)
    U=Table(T,n,d,sample_size(u),suc(u),V,w).ready()
    g,guards,out=smooth(U,T0,Q,L,t,u,K,N)
    cond=[*T.assumptions,*U.conditions,*U.assumptions,*guards,g.total,g.rules,g.dy]
    finish(close([*X,*terms,*T0.pars,*tail],cond,out))


if __name__=='__main__':test()
