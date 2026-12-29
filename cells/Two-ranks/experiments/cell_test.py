#!/usr/bin/env python3
"""Exhaustive small cases and exact numerical bounds for the two-rank draft.
No purported maps defeating the pigeonhole principle are needed. We test
the one-step lemma on arbitrary disjoint sets of holes, including cells
with many more than K holes. An untruncated count is used as a control.
"""
from itertools import product,combinations
from random import Random
from fractions import Fraction


def mul(x,y):
    # GF(16), X^4+X+1.
    z=0
    while y:
        if y&1:z^=x
        x=(x<<1)^(19 if x&8 else 0)
        y//=2
    return z


def P(y,b):
    if not y:return 0
    return y%16 ^ mul(b,P(y//16,b))


def reading(y,j,q,b,c):
    return y//q**j%q ^ mul(c,P(y//q**(j+1),b))%q


def accepted(y,labels,q):
    return all(reading(y,j,q,b,c)==d for j,(b,c,d) in enumerate(labels))


def weight(a,K):return (2*K-a)*a


def flag(holes,k):
    # Distinct polynomial values are equivalent to an increasing list.
    return any(len({P(y,t) for y in holes})>=k for t in range(16))


def local(A,q,K,j=0):
    # Each A[i] is any subset of the y passing the first j conditions.
    # No quotient by q^j may occur twice.
    holes=set().union(*A)
    assert len({y//q**j for y in holes})==len(holes)==sum(map(len,A))
    parts=[sorted(a)[:K] for a in A]
    m=sum(map(len,parts))
    target=sum(weight(len(a),K) for a in parts)
    keep=set().union(*parts)
    pairs=actual=paid=0
    for b,c in product(range(16),repeat=2):
        a,bins=[0]*q,[0]*q
        for y in holes:
            d=reading(y,j,q,b,c)
            a[d]+=1
            if y in keep:bins[d]+=1
        pairs+=sum(k*k for k in bins)
        for k,r in zip(bins,a):
            assert weight(min(K,r),K)>=weight(k,K)
        actual+=sum(weight(min(K,r),K) for r in a)
        paid+=sum(weight(k,K) for k in bins)
    assert actual>=paid==256*(2*K*m-pairs//256)-(pairs%256)
    # Here the whole suffix is at most 2 digits of GF(16), so the bad-b
    # allowance is 1/16, with q*K<=16 in these numerical cases.
    assert pairs<=256*m+(256//q+16)*m*(m-1)
    assert pairs<=256*(sum(len(a)**2 for a in parts)+2*q*K)
    assert actual>=256*(target-2*q*K)
    return Fraction(256*target-actual,256*q*K*K)


def exhaustive():
    worst=0
    for code in product(range(3),repeat=6):
        # Six distinct available holes. For each, include it in one of
        # two children or omit it. Test nonconsecutive values as well.
        A=[{y for y,v in zip([0,2,7,9,38,104],code) if v==c} for c in [1,2]]
        for a in A:
            for k in range(5):assert flag(a,k)==(len(a)>=k)
        worst=max(worst,local(A,2,4))
    print('All 729 pairs of disjoint subfamilies passed, worst normalized loss',worst)


def levels():
    rng=Random(123)
    q=4
    K=4
    for j in range(4):
        for trial in range(8):
            L=[(rng.randrange(16),rng.randrange(16),rng.randrange(q)) for i in range(j)]
            ys=[y for y in range(64*q**j) if accepted(y,L,q)]
            assert [y//(q**j) for y in ys]==list(range(64))
            A=[set() for i in range(q)]
            for y in ys:
                if rng.randrange(3)==0:A[rng.randrange(q)].add(y)
            local(A,q,K,j)
            for a in A:
                for k in range(K+1):assert flag(a,k)==(len(a)>=k)
    print('All 32 multilevel trials passed, including suffix uniqueness and clipped counts.')


def ranks():
    for K in range(1,33):
        for a in range(K+1):
            assert weight(a,K)==sum(min(i,j)<a for i in range(K) for j in range(K))
        for m in range(2*K+1):
            assert weight(min(K,m),K)>=weight(m,K)
    print('Two-rank identity and clipping checked through K=32.')


def parameters():
    for h in (512,516,520,960,1020,1024,1028,2048,4096,8192):
        H=1<<h
        v=4*h
        q,p=H,H**4
        K=1<<((H//v).bit_length()-1)
        J=1+H//(2**510*h)
        assert H//2<K*v<=H and K%16==0
        assert p==1<<v and p**3==H**12 and H*q*q*K<=p and K*K*H<p
        assert 3*J+1<K//16 and (2*v+2*h)*J+2*h<H and (J+1)*h<K*v
        assert (2*v+2*h)*K<=16*H and (K*p**6)%(16*H)==0
        assert 24*h*K<=16*H and 2*h+2*v+2*h<=3*v
        w=3*v
        assert (J+1)*w<H and w*K<=16*H and (K*p**3)%(16*H)==0
        assert H>=(8*h)**13 and K**9>=p**2 and K**13>=p**3
        assert (K+1)*32*h<=9*H and 8*K<p-1 and 10*J<q-1
        # Exact ceiling cube root of 2H
        lo,hi=0,1<<((h+3)//3)
        while lo+1<hi:
            a=(lo+hi)//2
            if a**3<2*H:lo=a
            else:hi=a
        t=hi*w**3
        assert 16*(4*t+2)<=1<<(h//2)
        assert (1<<14)*(h+6)*t*t<=H
        assert t*t*2*((2*t).bit_length()+1)<=H
        for B in (2*t,((16*H+v-1)//v)*v):
            r=B.bit_length()
            assert r<=h+5 and B%v==0 and 2*(B//v-1)*H**3<p and 2*r*(1<<(3*h//2))<p
            assert 6*(r+1)*v<=min(t//2,H)
        b=1<<(3*h//4)
        assert (b+1)*(32*h+1)+h<H and b**32==p**6
        assert v**4<H and 12*v+1<t//2
    print('Exact arithmetic and word budgets passed at ten sizes, including both sides of degree jumps.')


if __name__=='__main__':
    ranks()
    exhaustive()
    levels()
    parameters()
