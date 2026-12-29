"""Audit the shared direction in Sections 3--5 of OneShear.tex.
All equalities here are over integers. Nothing in this program is
called by an LK proof checker.
"""
from collections import Counter
from itertools import product
from random import Random
from .wordtest import field


def run(k,mod,deep):
    p=1<<k
    M,_=field(p,mod)
    F=range(p)
    stat=Counter()
    def line(c,u):return u,M[c][u]
    def delta(z,w):return z[0]^w[0],z[1]^w[1]
    def crop(z,u):return z[0]&u,z[1]&u
    def times(a,z):
        r=0;i=0
        while z:
            r^=M[a][z%p]<<i
            z>>=k;i+=k
        return r
    def T(z,c,a,b,mask):
        x,y=z
        t=(times(a,y^times(c,x))<<k)^b
        return crop((x^t,y^times(c,t)),mask)
    # Verify the full multiset identity of masks including a partial pair.
    for width in range(1,k+1):
        m=(1<<width)-1
        vis=list(product(range(m+1),repeat=2))
        directions=[[crop(line(c,u),m) for u in F] for c in F]
        actual=Counter(pair for line0 in directions for pair in line0)
        expect=Counter(crop(z,m) for z in product(F,repeat=2))
        expect[(0,0)]+=p
        expect.subtract(crop((0,u),m) for u in F)
        assert actual==expect
        stat['mask identities']+=1
        # The two sides of the variance identity on every pair of point
        # indicators, including the vertical-line correction.
        for z,w in product(vis,repeat=2):
            h=delta(z,w)
            a=sum(sum(1 for u in row for v in row if delta(u,v)==h)
                  for row in directions)
            b=p*sum(row.count(h) for row in directions)
            assert a==b==p*expect[h]
            stat['variance entries']+=1
    # In a pair s!=t the difference spans all coefficient pairs.
    # Check the composition itself at zero and a basis, sufficient since
    # T is affine over the two element field. Include a truncated top block.
    for s,t in product(F,repeat=2):
        if s==t:continue
        rel={(M[s^t][a],M[s^t][b]) for a,b in product(F,repeat=2)}
        assert len(rel)==p*p
        stat['relative label laws']+=1
        for width in range(k+1,deep+1):
            mask=(1<<width)-1
            base=[(0,0)]+[(1<<i,0) for i in range(width)]+[(0,1<<i) for i in range(width)]
            for c,a,b in product(F,repeat=3):
                for z in base:
                    w=T(z,c,M[t][a],M[t][b],mask)
                    v=T(w,c,M[s][a],M[s][b],mask)
                    assert v==T(z,c,M[s^t][a],M[s^t][b],mask)
                    stat['affine tests']+=1
    # Check the entire overlap formula on nonconstant small indicators.
    # The score is a true mean only in this finite diagnostic.
    r=k+1
    mask=(1<<r)-1
    pts=list(product(range(1<<r),repeat=2))
    seed=Random(p+7)
    f={z:seed.randrange(2) for z in pts}
    g={z:seed.randrange(2) for z in pts}
    moves=[(c,a,b) for c,a,b in product(F,repeat=3)]
    def total(s,t):
        count=0
        for c,a,b in moves:
            sa,sb,ta,tb=M[s][a],M[s][b],M[t][a],M[t][b]
            count+=sum(f[T(z,c,sa,sb,mask)]*g[T(z,c,ta,tb,mask)] for z in pts)
        return count
    goal=total(1,0)
    for s,t in [(0,1),(1,p-1),(p-2,1)]:
        assert total(s,t)==goal
        stat['overlap sums']+=1
    print(p,dict(stat),flush=True)


if __name__=='__main__':
    run(2,7,5)
    run(3,11,5)
