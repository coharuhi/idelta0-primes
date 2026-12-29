"""Exhaustive small tests of the moving digit and independent mask tests."""
from itertools import product
from random import Random


def trial():
    rng=Random(311)
    # For q=4 and K=2 take 4 children with 0,...,K representatives.
    q,K=4,2
    seen=0
    for a in product(range(K+1),repeat=q):
        for b in product(range(K+1),repeat=q):
            old=new=0
            for z,t in product(range(q),repeat=2):
                old+=int((K-a[t])**2<=z)
                new+=int((K-b[z])**2<=t)
            assert old==sum(q-(K-i)**2 for i in a)
            assert new==sum(q-(K-i)**2 for i in b)
            seen+=1
    print(seen,'pairs of clipped occupancy vectors matched both means.')
    checks=0
    for k in (1,2,3,7,9):
        v=4*(k+1)
        K=1<<k
        q=K*K
        p=1<<v
        for J in range(1,10):
            off=2*k*(J+1)
            word=rng.getrandbits(off+2*v*J)
            d=[(word//q**j)%q for j in range(J+1)]
            for j in range(J+1):
                assert word//(q**(j+1))%q**(J-j)==sum(d[i]*q**(i-j-1) for i in range(j+1,J+1))
            masks=[]
            for l in range(J+1):
                bits=4*k+2*v if l<J else 2*k
                masks.append(rng.getrandbits(bits))
            def place(l,r):
                if r<4*k:return 2*k*l+r
                return off+2*v*l+(r-4*k)
            def full(l):
                return sum(1<<place(l,r) for r in range(4*k+2*v) if masks[l]>>r&1)
            for j in range(J+1):
                last=full(j-1) if j else 0
                for tick in range(6*v+1):
                    updated=0
                    for l in (j-1,j):
                        if l<0:continue
                        for r in range(4*k+2*v):
                            if (l==j-1 and tick<=r) or (l==j and 3*v+r<tick):
                                if (masks[l]>>r)&1:updated|=1<<place(l,r)
                    assert (updated^last).bit_count()<=1
                    if tick==0:assert updated==last
                    if tick==3*v:assert updated==0
                    if tick==6*v:assert updated==full(j)
                    assert updated<1<<(off+2*v*J)
                    last=updated
                    checks+=1
    print(checks,'tick and endpoint checks passed.')

if __name__=='__main__':trial()
