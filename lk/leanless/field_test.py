"""Finite tests for the variant with field entries, partial leading blocks
and common labels. These tests are neither assumed by nor read by the LK checker.
"""
from functools import cache
from itertools import product
from random import Random
from collections import Counter
import sys
rng=Random(47122)

# Irreducible polynomials in the small examples.
mods={1:3,2:7,3:11,4:19,5:37}

def field(k):
    p=1<<k
    @cache
    def times(a,b):
        if not b:return 0
        c=a<<1
        if c>=p:c^=mods[k]
        return (a if b&1 else 0)^times(c,b>>1)
    return p,times


def change(k,r,times):
    p=1<<k
    mask=(1<<r)-1
    def shear(z,pair,t):
        x,y=z[1-t],z[t]
        a,b=pair
        d=b
        for i in range(k,r,k):d^=times(a,(y>>(i-k))&(p-1))<<i
        return (y,x^(d&mask)) if t==0 else (x^(d&mask),y)
    return shear


def odd(k,r):
    p,m=field(k)
    S=change(k,r,m)
    n=0
    zlist=list(product(range(1<<r),repeat=2))
    def prefix(z,i,t):
        return z[1-t]>>i,z[t]>>(i+t)
    for t,i in product(range(2),range(r)):
        j=i//k
        if not j:
            for a in range(p):
                for z in zlist:
                    u,v=[prefix(S(z,(a,b),t),i,t) for b in [0,1<<i]]
                    assert u==(v[0]^1,v[1])
                n+=1
        else:
            for a,c in product(range(p),repeat=2):
                if a==c:continue
                b,d=rng.randrange(p),rng.randrange(p)
                e=next(y for y in range(1,p) if m(a^c,y)==1<<(i%k))
                for z in zlist:
                    x,y=z[1-t],z[t]
                    y^=e<<((j-1)*k)
                    x^=(m(a,e)<<(j*k))&((1<<r)-1)
                    w=(y,x) if t==0 else (x,y)
                    assert prefix(S(z,(a,b),t),i,t)==prefix(S(w,(a,b),t),i,t)
                    u,v=[prefix(S(z0,(c,d),t),i,t) for z0 in [z,w]]
                    assert u==(v[0]^1,v[1])
                n+=1
    return n

def labels(k):
    p,m=field(k)
    n=0
    for c in range(p):
        for d in range(c):
            pairs={(m(a,c)^b,m(a,d)^b) for a,b in product(range(p),repeat=2)}
            assert len(pairs)==p*p
            assert len({m(a,c)^m(a,d) for a in range(p)})==p
            n+=1
    return n


def compose(k):
    p,m=field(k)
    done=0
    for r in range(1,5*k+2):
        for _ in range(200):
            z=(rng.randrange(1<<r),rng.randrange(1<<r))
            live=z
            big=z
            steps=rng.randrange(1,1+min(r,(p-2)//3))
            if (r+k-1)//k+2*steps>=p:continue
            large=((r+k-1)//k+2*steps)*k
            S=change(k,large,m)
            def value(x,t):
                y=0
                for i in reversed(range(0,large,k)):y=m(y,t)^((x>>i)&(p-1))
                return y
            table=[[value(x,t) for x in z] for t in range(p)]
            for j in range(steps):
                R=r-j-1
                T=change(k,R,m)
                mask=(1<<R)-1
                live=tuple(x&mask for x in live)
                for side in [0,1]:
                    a,b=rng.randrange(p),rng.randrange(p)
                    big=S(big,(a,b),side)
                    live=T(live,(a,b),side)
                    assert live==tuple(x&mask for x in big)
                    for t,row in enumerate(table):
                        row[1-side]^=m(m(a,t),row[side])^b
                        assert [value(x,t) for x in big]==row
                    done+=1
    return done


def correlation(k,r):
    p,m=field(k)
    S=change(k,r,m)
    domain=list(product(range(1<<r),repeat=2))
    idx={z:i for i,z in enumerate(domain)}
    pairs=list(product(range(p),repeat=2))
    n=0
    for _ in range(12):
        c,d=rng.sample(range(p),2)
        f,g=[[rng.randrange(2) for z in domain] for i in range(2)]
        def av(h,t):return [sum(h[idx[S(z,a,t)]] for a in pairs) for z in domain]
        def dot(u,v):return sum(x*y for x,y in zip(u,v))
        U=av(av(f,0),1)
        V=av(g,0)
        exact=dot(U,V)
        obs=0
        for a,b,h,j,l,u in product(range(p),repeat=6):
            def image(z,c):
                w=S(z,(m(c,a),m(c,b)),1)
                return idx[S(w,(m(c,h)^j,m(c,l)^u),0)]
            obs+=sum(f[image(z,c)]*g[image(z,d)] for z in domain)
        assert obs==exact
        n+=1
    return n

if __name__=='__main__':
    print('odd prefix identities',sum(odd(k,r) for k in (1,2,3) for r in range(1,6)),flush=True)
    print('label pairs',sum(labels(k) for k in range(1,6)),flush=True)
    print('partial truncations and polynomial evaluations',sum(compose(k) for k in [3,4,5]),flush=True)
    print('direct full-label intersections',sum(correlation(k,r) for k,r in [(1,3),(2,2),(2,3)]),flush=True)
