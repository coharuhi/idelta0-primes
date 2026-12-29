"""Integer checks for the two-parameter shear, independent of the LK proofs.
Run with standard Python 3, without optional packages. All fields here
use the recursive basis described in the mathematical draft.
"""
from collections import Counter
from itertools import product
from random import Random


def tower(k):
    if k==1:return [[0,0],[0,1]]
    h=k//2
    L=tower(h)
    B=1<<h
    c=B//2
    def mul(x,y):
        a,b=x%B,x//B
        u,v=y%B,y//B
        return (L[a][u]^L[c][L[b][v]]) + B*(L[a][v]^L[b][u]^L[b][v])
    p=1<<k
    M=[[mul(x,y) for y in range(p)] for x in range(p)]
    assert all(len(set(row))==p for row in M[1:])
    return M


def run(k):
    n=1<<k
    F=range(n)
    M=tower(k)
    cube=[M[a][M[a][a]] for a in F]
    inv=[0]+[M[a].index(1) for a in F if a]
    sg=[1-2*(a>>(k-1)) for a in F]
    chars={u:[sg[M[inv[cube[u]]][b]] for b in F] for u in F if u}
    assert max(Counter(cube).values())<=3
    assert Counter(M[x][x]^x for x in F)==Counter({b:2 for b in F if sg[b]==1})
    for u in chars:
        dist=Counter(cube[a]^cube[a^u] for a in F)
        assert all(dist[v]==1+sg[1]*chars[u][v] for v in F)
    # Exact entries, on every pair of point indicators up to a common
    # translation. The right side is the diagonal, the row-mean correction
    # and the signed terms. The two sides are multiplied by n^4.
    for u,v in product(F,repeat=2):
        left=sum(cube[a]^cube[a^u]==v for a in F)-1
        right=(n*(v==0)-1) if u==0 else sg[1]*chars[u][v]
        assert left==right
    # Every additive character of the two coordinates. The square of its
    # sum along the cubic is bounded by 4n unless it is constant.
    spectrum=Counter()
    for i,j in product(F,repeat=2):
        if i==j==0:continue
        sq=sum(sg[M[i][a]^M[j][cube[a]]] for a in F)**2
        assert sq<=4*n
        spectrum[sq]+=1
    print(n, 'derivative law and moment entries',n*n,
          'character squares',dict(sorted(spectrum.items())),flush=True)
    if n>16:return
    rng=Random(n+101)
    trials=256
    for _ in range(trials):
        raw=[[rng.randrange(-5,9) for b in F] for a in F]
        s=sum(map(sum,raw))
        f=[[n*n*x-s for x in row] for row in raw]
        energy=sum(x*x for row in f for x in row)
        direct=sum(sum(f[r^a][b^cube[a]] for a in F)**2
                   for r,b in product(F,repeat=2))
        rhs=n*energy-sum(sum(row)**2 for row in f)
        bessel=0
        for u,sign in chars.items():
            coef=[sum(x*y for x,y in zip(row,sign)) for row in f]
            rhs+=sg[1]*sum(coef[r]*coef[r^u] for r in F)
            bessel+=sum(z*z for z in coef)
        assert direct==rhs
        assert bessel<=3*n*energy
        assert direct<=4*n*energy
    print(n,'signed arrays',trials,flush=True)


if __name__=='__main__':
    for k in (1,2,4,8):run(k)
