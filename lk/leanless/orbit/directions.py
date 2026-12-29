"""Finite audit of the geometric identities in OneShear.tex.
Exhaust all section pairs, all slopes, source points and partial widths
in small binary fields. The theorem for general sizes is mathematical.
"""
from collections import Counter
from itertools import product
from functools import lru_cache


def run(v,modulus,maximum):
    p=1<<v
    K=range(p)
    def mul(a,b):
        s=0
        while b:
            if b&1:s^=a
            a<<=1
            if a>=p:a^=modulus
            b>>=1
        return s
    mult=[[mul(x,y) for y in K] for x in K]
    assert all(len(set(mult[x]))==p for x in K if x)
    @lru_cache(None)
    def times(a,x):
        if not x:return 0
        return mult[a][x%p]^(times(a,x>>v)<<v)
    def shear(z,c,a,b,mask):
        x,y=z
        u=b^(times(a,y^times(c,x))<<v)
        return (x^u)&mask,(y^times(c,u))&mask
    def add(z,w):return z[0]^w[0],z[1]^w[1]
    def d(c,u):return u,mult[c][u]
    def shift(z,i):return z[0]<<(v*i),z[1]<<(v*i)
    def trim(z,m):return z[0]&m,z[1]&m
    def xor(z,w,m):return trim(add(z,w),m)
    stat=Counter()
    for c,m in product(K,repeat=2):
        if c==m:continue
        row={(a^mult[c][r],a^mult[m][r]) for a,r in product(K,repeat=2)}
        assert len(row)==p*p
        for width in range(1,v+1):
            pairs=Counter(trim(add(d(c,u),d(m,w)),(1<<width)-1)
                          for u,w in product(K,repeat=2))
            assert len(pairs)==4**width
            assert set(pairs.values())=={4**(v-width)}
            stat['block averages']+=1
    for r in range(1,maximum+1):
        mask=(1<<r)-1
        for c in K:
            for a,b in product(K,repeat=2):
                for z in product(range(1<<r),repeat=2):
                    t=shear(z,c,a,b,mask)
                    assert shear(t,c,a,b,mask)==z
                    assert trim(shear(z,c,a,b,mask>>1),mask>>1)==trim(t,mask>>1)
                    stat['involutions']+=1
            # The intercept cancels from differences, as does the input.
            # Check every translation on a basis and zero using both intercepts.
            for j in range(1,(r+v-1)//v):
                prefix=mask^((1<<(v*j))-1)
                for a,a2,u in product(K,repeat=3):
                    if a==a2:continue
                    delta=xor(shift((0,u),j-1),shift(d(c,mult[a][u]),j),mask)
                    target=trim(shift(d(c,mult[a^a2][u]),j),prefix)
                    points=[(0,0)]+[(1<<i,0) for i in range(r)]+[(0,1<<i) for i in range(r)]
                    for z in points:
                        for k,b,want in [(a,1,(0,0)),(a2,p-1,target)]:
                            x=shear(z,c,k,b,mask)
                            y=shear(add(z,delta),c,k,b,mask)
                            assert trim(add(x,y),prefix)==want
                            stat['prefix translations']+=1
    print(p,maximum,dict(stat),flush=True)


if __name__=='__main__':
    run(2,7,5)
    run(3,11,5)
