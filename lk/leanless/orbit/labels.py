"""An economical family of shear labels. No hypothesis about input tests.
Small finite checks of the exact incidence graph and the second moment.
"""
from itertools import product
from random import Random
from .wordtest import field


def test(p,mod):
    M,ev=field(p,mod)
    F=range(p)
    inv=[0]+[M[x].index(1) for x in range(1,p)]
    def f(A,B,D,c):
        u=A^M[c][D]
        return u,B^M[A][u]
    count=0
    for c,m in product(F,repeat=2):
        if c==m:continue
        k=M[m][inv[c^m]]
        l=M[c][inv[c^m]]
        cases=set()
        for a,b,d in product(F,repeat=3):
            u,H=f(a,b,d,c)
            v,J=f(a,b,d,m)
            x=H^M[k][M[u][u]]
            y=J^M[l][M[v][v]]
            assert y==x^M[u][v]
            cases.add((u,v,x))
            count+=1
        assert len(cases)==p**3
    # Direct second moment check for signed tests with zero mean.
    rng=Random(401+p)
    for _ in range(80):
        a=[[rng.randrange(-64,65) for _ in F] for _ in F]
        s=sum(map(sum,a))
        g=[[u*p*p-s for u in row] for row in a]
        norm=sum(u*u for row in g for u in row)
        residual=sum(sum(row)**2 for row in g)
        total=sum(sum(g[v][x^M[u][v]] for v in F)**2 for u,x in product(F,repeat=2))
        assert total==p*norm-residual
    print('GF('+str(p)+')',count,'ordered section and label cases, 80 moment identities')


if __name__=='__main__':
    test(4,7)
    test(8,11)
    test(16,19)
