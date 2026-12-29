"""Finite tests of the mathematical connections. This is separate from checking proofs."""
from itertools import product
from collections import Counter


def dyadic(a):
    D=a & -a
    return D,a//D


def check_costs():
    # Boundary cases of the new integer loss estimate. Avoid expanding
    # r^(2^46) even in the test driver.
    for k in range(64,2049):
        r=1<<k
        top=(k+1)<<47
        assert top**8<r**7
        assert 65536*(2*r**3)*((k+1)<<46)<=r**8
        assert (2*r**3)**2<=r**8
    for s in range(1,42):
        A=2*s*s
        def weight(p):
            u,v=divmod(p,A)
            return (2*A*A+(A+v)**2)<<u
        for x in range(2*A):
            assert weight(x)+weight(x+2*s)<=weight(x+A+s+1)


def check_completions():
    for n in range(1,7):
        for row in product((-1,0,1),repeat=n):
            for word in product((-1,1),repeat=n):
                def score(default):
                    return sum(x*(y or default) for x,y in zip(word,row))
                actual=sum(x*y for x,y in zip(word,row))
                assert 2*actual==score(1)+score(-1)
                assert abs(actual)<=max(abs(score(1)),abs(score(-1)))


def rounded(c,x,m):
    return (c*x)//m


def check_family(bits,samples):
    n=len(bits)
    g=1<<(n.bit_length()-1)
    weights=Counter([0])
    for row in samples:
        nxt=Counter()
        for v,c in weights.items():
            for e in row:nxt[(v+e)%g]+=c
        weights=nxt
    flat=Counter(sum(choice)%g for choice in product(*samples))
    assert flat==weights
    M=sum(flat.values())
    def f(l,a,x):
        D,d=dyadic(a)
        return bits[l+d*(x%D)]
    def total(l,a,x):
        return sum(c*f(l,a,z+x) for z,c in flat.items())
    trials=0
    for a in range(1,n//2+1):
        D,_=dyadic(a)
        for l in range(n-2*a+1):
            for z in range(g):
                assert f(l,2*a,z)+f(l,2*a,z+D)==f(l,a,z)+f(l+a,a,z)
            x,x1,y,z=total(l,2*a,0),total(l,2*a,D),total(l,a,0),total(l+a,a,0)
            assert x+x1==y+z
            for c in range(1,14):
                if c*abs(x-x1)>=M:continue
                trials+=1
                assert abs(2*rounded(c,x,M)-rounded(c,y,M)-rounded(c,z,M))<=2
    return trials


def check_cosets():
    # Exhaust every binary input on up to eight points and every subgroup.
    for j in range(1,4):
        n=1<<j
        for f in product((0,1),repeat=n):
            for row in product(range(n),repeat=2):
                v=[sum(f[(x+y)%n] for y in row) for x in range(n)]
                for i in range(j):
                    z=1<<(j-i-1)
                    def osc(f,w):
                        return max(max(f[a::w])-min(f[a::w]) for a in range(w))
                    pair=[v[x]+v[(x+z)%n] for x in range(n)]
                    assert osc(pair,z)<=2*osc(v,2*z)


def check_walk():
    # Test the local equations used to realize the abstract protocol, on tiny
    # systems. There is no assumption here that the large numeric guards hold.
    transitions=0
    for j in (1,2,3):
        n=1<<j
        domain=range(n)
        def rotate(x,z):return (x+z)%n
        for f in product(range(3 if j<3 else 2),repeat=n):
            width=max(f)-min(f)
            for s,t in product(domain,repeat=2):
                old=[f[rotate(x,s)]+f[rotate(x,t)] for x in domain]
                for i in range(j):
                    z=1<<(j-i-1)
                    # Check the matching that witnesses the two previous
                    # differences, including wraparound in the reversed case.
                    for x in domain:
                        for y in range(x%z,n,z):
                            a,b=(y,rotate(y,z)) if (x-y)%(2*z)==0 else (rotate(y,z),y)
                            assert (a-x)%(2*z)==0 and (b-x-z)%(2*z)==0
                            assert old[a]+old[b]==old[y]+old[rotate(y,z)]
                    for left,right in product((False,True),repeat=2):
                        v,u=rotate(s,0 if left else z),rotate(t,0 if right else z)
                        for x in domain:
                            row1=(f[rotate(x,s)],f[rotate(x,s+z)])
                            row2=(f[rotate(x,t)],f[rotate(x,t+z)])
                            assert abs(row1[0]-row1[1])<=width
                            assert abs(row2[0]-row2[1])<=width
                            assert sum(row1)+sum(row2)==old[x]+old[rotate(x,z)]
                            assert row1[not left]+row2[not right]==f[rotate(x,v)]+f[rotate(x,u)]
                            transitions+=1
    print(transitions,'selected row identities tested')


if __name__=='__main__':
    check_costs()
    check_completions()
    check_cosets()
    check_walk()
    examples=[((0,1),(0,2),(0,4)),((2,0,3),(7,1,1)),((1,1),(3,2),(2,5))]
    print(sum(check_family(bits,row) for n in range(1,10)
              for bits in product((0,1),repeat=n) for row in examples),'rounded joins tested')
