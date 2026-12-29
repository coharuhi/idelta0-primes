"""Integer sanity checks of the numerical margins in OneShear.tex.
For the exponential comparisons verify the bottom and a uniform
one-step bound. The remaining cases include both sides of dyadic jumps.
These tests do not form part of either LK verification.
"""
from fractions import Fraction as Q


def cube_root(n):
    lo,hi=0,1<<(1+(n.bit_length()+2)//3)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3>=n:hi=m
        else:lo=m
    assert (hi-1)**3<n<=hi**3
    return hi


def margins(H):
    ell=1
    while 2**ell<H:ell*=2
    q=1<<ell
    assert H<=q<H**2 and ell>=512
    v=32*ell
    assert v&(v-1)==0
    N=2*H
    J=(H+ell-1)//ell
    assert (J+3)*ell<=2*H
    D=q**3
    tau=Q(16,q**4)
    e=Q(1,q**12)
    theta=Q(1,q**14)
    eta=Q(1,q**15)
    p=q**32
    # In the interval induction J is only an upper bound.
    assert 2*J*D*tau<Q(1,8) and (q+2)*D*e<Q(1,8)
    assert Q(1,D)+(2*J+1)*tau<=Q(2,D)
    assert (q+1)*e<=tau and N*theta<=e
    assert (2*N+2)*e<=Q(1,D)
    k=16*ell
    P=q**16
    assert P*P==p and 1000*(N+1)**2*P**6<p**6
    assert 2*k*theta<=e
    # Insertion and the random-line variance, then telescoping.
    assert Q(4,D)*(Q(1,P)+2*e)<=Q(1,q**14)
    assert (N//2)*(Q(2,q**7)+(2*N+1)*e)+2*(2*N+2)*e<=Q(3,q**6)
    assert q*q*(Q(9,D**2)+Q(3,q**6))+(2*N*q+1+3*q+q*q)*e<=tau
    assert (H+k-1)//k+J<P
    # Uniform point separation, both advice lengths and storage.
    assert 2*(ell+7)**2*(16*H)*q**30<p
    w=3*v
    t=cube_root(2*H)*w**3
    assert (t*ell)**2<=H
    assert (ell+14)*v+3<=t and 8*t+1<q
    for b in (2*t,16*H):
        r=b.bit_length()
        assert r+1<=ell+7
        bits=b-(r+2)*v
        assert bits >= (t+6*v+3 if b==2*t else 5*N+6*v+N.bit_length()+1)
        if b==2*t:assert t*b*(r+1)<H
    assert theta-8*t*eta>eta
    assert (H+v-1)//v+J<p


if __name__=='__main__':
    assert (3*96**3*1026**4)**6 < 1<<512
    assert 514**24 < 2*513**24
    count=0
    for k in (512,513,514,699,767,868,1023,1024,1025,2047,2048):
        for d in (-1,0,1):
            H=(1<<k)+d
            if H<1<<512:continue
            margins(H)
            count+=1
    print(count,'parameter cases and the base and ratio for the growth bound passed')
