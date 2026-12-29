"""Finite exact checks for TwoShears.md. No NumPy and no real arithmetic."""
from itertools import product
from random import Random
from collections import Counter
import sys
rng=Random(47119)


def state(x,y,r):
    return sum(((y>>i)&1)<<(2*i) | ((x>>i)&1)<<(2*i+1) for i in range(r))


def lanes(z,r):
    return tuple(sum(((z>>(2*i+j))&1)<<i for i in range(r)) for j in (1,0))


def drift(y,a,r,k):
    val=0
    for i in range(k):
        if a>>i&1:val^=y>>(i+1)
    return val


def action(z,n,r,k,lane):
    x,y=lanes(z,r)
    if lane==0:x,y=y,x
    a=n&((1<<k)-1)
    b=n>>k
    x^=drift(y,a,r,k)^((b>>max(k-r,0))<<max(r-k,0))
    if lane==0:x,y=y,x
    return state(x,y,r)


def flip(z,j):return z^(1<<j)


def test_cancellation(r,k):
    # For every distinct pair of slopes the joint prefix table is
    # invariant under flipping the final bit of only the second prefix.
    space=range(1<<(2*r))
    answers=0
    for t in (0,1):
        maps=[[action(z,a,r,k,t) for z in space] for a in range(1<<k)]
        for i in range(r):
            j=2*i+t
            mask=(1<<(j+1))-1
            if i+k>=r:
                b=1<<(2*k+i-r)
                for a in range(1<<k):
                    for z in space:assert action(z,a^b,r,k,t)==flip(maps[a][z],j)
                    answers+=1
                continue
            for a,c in product(range(1<<k),repeat=2):
                if a==c:continue
                paired=Counter((u&mask,v&mask) for u,v in zip(maps[a],maps[c]))
                for (u,v),n in paired.items():assert paired[u,flip(v,j)]==n
                d=(a^c).bit_length()
                for z in space:
                    w=action(flip(maps[a][z],2*(i+d)+1-t),a,r,k,t)
                    assert (maps[a][w]&mask)==(maps[a][z]&mask)
                    assert (maps[c][w]&mask)==flip(maps[c][z]&mask,j)
                answers+=1
    return answers


def test_average(r,k):
    # All primitive kernels in the two-stage product are doubly stochastic.
    n=1<<(2*r)
    L=1<<(2*k)
    moves=[[[action(z,a,r,k,t) for z in range(n)] for a in range(L)] for t in (0,1)]
    for m in moves:
        for i,row in enumerate(m):
            assert all(row[row[z]]==z for z in range(n))
            for j in range(L):
                assert all(row[m[j][z]]==m[i^j][z] for z in range(n))
    def avg(f,t):return [sum(f[row[z]] for row in moves[t]) for z in range(n)]
    def dot(f,g):return sum(u*v for u,v in zip(f,g))
    # Check every reveal in the hybrid. Use exact integer numerators.
    for _ in range(20):
        u,v=([rng.randrange(2) for _ in range(n)] for i in range(2))
        left=avg(avg(u,0),1)
        right=avg(avg(v,0),1)
        a,b=avg(u,0),right
        assert dot(left,right)==L*dot(a,b)
        assert [x*L for x in a]==avg(a,0)
        assert [x*L for x in b]==avg(b,1)
        def approx(f,j):
            # Values divided by n equal conditional expectations.
            return [sum(f[z%(1<<j)::1<<j])<<j for z in range(n)]
        old=n*sum(a)*sum(b)
        for j in range(2*r):
            A,B=approx(a,j+1),approx(b,j+1)
            new=dot(A,B)
            h,g=(A,b) if j%2 else (B,a)
            h=[h[z]-h[flip(z,j)] for z in range(n)]
            assert 2*(new-old)==n*dot(h,g)
            y=avg(h,j%2)
            assert dot(y,g)==L*dot(h,g)
            if j//2+k>=r:assert not any(y)
            else:assert dot(y,y)*(1<<k)==L**2*dot(h,h)
            old=new
        assert old==n*n*dot(a,b)
    return 20*2*r


def label(c,a,b,width):
    # A window of a binary polynomial product.
    ans=b
    for i in range(c.bit_length()):
        if c>>i&1:ans^=a>>i
    return ans&((1<<width)-1)


def labels():
    n=0
    for l in range(1,5):
        for w in range(1,5):
            for c in range(1<<l):
                for d in range(c):
                    joint=Counter((label(c,a,b,w),label(d,a,b,w))
                         for a in range(1<<(l+w-1)) for b in range(1<<w))
                    assert len(joint)==1<<(w*2)
                    assert set(joint.values())=={1<<(l-1)}
                    n+=1
    return n


def shrinks():
    # Dropping early bits commutes with the maps even when the boundary covers the entire short word.
    n=0
    for r in range(2,7):
        for k in range(1,9):
            for u in range(1,r):
                for _ in range(200):
                    t,z,l=rng.randrange(2),rng.randrange(1<<(2*r)),rng.randrange(1<<(2*k))
                    x=action(z,l,r,k,t)
                    assert x>>(2*u)==action(z>>(2*u),l,r-u,k,t)
                    n+=1
    return n


if __name__=='__main__':
    print('prefix cancellations',sum(test_cancellation(r,k) for r in range(1,6) for k in range(1,4)),flush=True)
    print('conditional comparisons',sum(test_average(r,k) for r in range(1,5) for k in range(1,3)),flush=True)
    print('pairs of label outputs',labels(),flush=True)
    print('truncation tests',shrinks(),flush=True)
