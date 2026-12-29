"""Finite checks for the realization in Anchors.md.
These are tests of individual identities. They are outside the LK proof.
"""
from itertools import product
from functools import cache
from random import Random
from leanless.field_test import field

def labels(n):
    def index(l,a,y):
        d=a&-a
        assert y<d and 0<=l<=n-a
        u=2*(l*(n+1)+a)
        if not y:return u
        if y*2==d:return u+1
        return 2*n*(n+1)+(l*n+a-1)*n+y
    at={}
    for l in range(n):
        for a in range(1,n-l+1):
            D=a&-a
            for y in range(D):
                key=index(l,a,y)
                assert key<8*n**3 and key not in at
                at[key]=(l,a,y)
    return index,at


def intervals(n):
    index,at=labels(n)
    # A position is a formal variable. Equality of multisets checks
    # the bit identity for every choice of input predicate simultaneously.
    def position(key,z):
        l,a,y=at[key]
        D=a&-a
        return l+(a//D)*((y^z)%D)
    pairs=links=0
    for l in range(n):
        for a in range(1,(n-l)//2+1):
            parent=index(l,2*a,0)
            left,right=index(l,a,0),index(l+a,a,0)
            for z in range(n):
                assert sorted([position(parent,z),position(parent+1,z)])==sorted([position(left,z),position(right,z)])
                pairs+=1
    for l in range(n):
        for z in range(n):assert position(index(l,1,0),z)==l
    for i in range(n.bit_length()-1):
        for k,(l,a,y) in at.items():
            D=a&-a
            yy=y^(1<<i)%D
            k0,k1=sorted((k,index(l,a,yy)),key=lambda t:at[t][2]>>i)
            for z in range(n):
                assert sorted([position(k,z),position(k,z^(1<<i))])==sorted([position(k0,z),position(k1,z)])
            for yp in range(D):
                if yp>>(i+1)!=y>>(i+1):continue
                l0,l1=sorted((index(l,a,yp),index(l,a,yp^(1<<i)%D)),key=lambda t:at[t][2]>>i)
                assert all(at[u][2]>>i==at[v][2]>>i for u,v in [(k0,l0),(k1,l1)])
                links+=1
    return pairs,links


def cyclic(n):
    from math import gcd
    def tag(l,a,y,e=0):
        k=2*((n*y+l)*(n+1)+a)+e
        assert k<4*n**3
        return k
    rows={}
    pairs=edges=splits=0
    for l in range(n):
        for a in range(1,n-l+1):
            D=gcd(n,a)
            for y in range(n):
                code=tag(l,a,y)
                assert code not in rows
                rows[code]=l,a,y
            if D>1:
                code=tag(l,a,0,1)
                assert code not in rows
                rows[code]=l,a,D//2
    def sample(k,t):
        l,a,y=rows[k]
        D=gcd(n,a)
        return l+(a//D)*((y+t)%D)
    for l in range(n):
        for a in range(1,(n-l)//2+1):
            parent=tag(l,2*a,0)
            for t in range(n):
                assert sorted([sample(parent,t),sample(parent+1,t)])==sorted(
                    [sample(tag(l,a,0),t),sample(tag(l+a,a,0),t)])
                pairs+=1
    for i in range(1,n.bit_length()):
        v=n>>i
        linked={}
        for code,(l,a,y) in rows.items():
            r=y%v
            line=sorted([tag(l,a,y),tag(l,a,(y+v)%n)],key=lambda k:rows[k][2]%(2*v))
            old=tuple(rows[k][2]%(2*v) for k in line)
            assert old==(r,v+r)
            for t in range(n):
                assert sorted([sample(code,t),sample(code,t+v)])==sorted([sample(k,t) for k in line])
                splits+=1
            prev,count=linked.get((l,a,r),(line,0))
            if i==1:assert prev==line
            else:
                assert all(rows[h][2]%(2*v)==rows[k][2]%(2*v) for h,k in zip(line,prev))
            linked[l,a,r]=line,count+1
        edges+=sum(count*count for _,count in linked.values())
    return pairs,splits,edges


def rivals(k,P,d,r):
    # Small independent matrix instances. The two signal polynomials
    # agree at zero. Zero predictor entries split into opposite signs.
    p,mul=field(k)
    W=2*p*p//P
    T=P*W
    assert P<=p and T==2*p*p and 2*d*r*r<P
    @cache
    def eval0(a,z):
        value=0
        for bit in reversed(range(d+1)):value=mul(value,z)^((a>>bit)&1)
        return value
    @cache
    def table(a):
        return sum(3<<(2*(x*p+u)) for x,u in product(range(p),repeat=2) if mul(eval0(a,x),u)&1)
    full=(1<<T)-1
    split=full//3
    rng=Random(731)
    scores=bad=free=checked=0
    for first in range(1<<(d+1)):
        second=first^rng.choice([2*i for i in range(1,1<<d)])
        g=(table(first)&split)|(table(second)&(full^split))
        def agrees(q):return full^(g^table(q))
        good=[a for a in range(1<<(d+1)) if 2*r*agrees(a).bit_count()>=(r+1)*T]
        assert first in good and second in good
        assert 2*r*agrees(first).bit_count()>(r+1)*T
        Q=[next((a for a in good if a!=first and eval0(a,z)==eval0(first,z)),first) for z in range(P)]
        assert first in Q and any(a!=first for a in Q)
        G=[agrees(q) for q in Q]
        Gsum=P*sum(t.bit_count() for t in G)
        Csum=0
        for j,q in enumerate(Q):
            active=q!=first
            bad+=active
            free+=not active
            H=[eval0(q,z)==eval0(first,z) for z in range(P)]
            if active:
                assert sum(H)<=d
                assert (r+1)*P*T<=2*r*P*G[j].bit_count()
            for z,a in enumerate(Q):
                h=T-(G[j]^G[z]).bit_count()
                Csum+=h
                if active:assert 2*h<=T+d*W+T*H[z]
        totalG=totalC=0
        for t in range(T):
            l=sum((v>>t)&1 for v in G)
            m=P-l
            g0=P*l
            c0=l*l+m*m
            totalG+=g0
            totalC+=c0
            assert r*r*P*P+4*r*g0<=2*r*r*c0+(2*r+1)*P*P
            checked+=1
        assert (totalG,totalC)==(Gsum,Csum)
        scores+=1
    return scores,bad,free,checked


def curves(k):
    # Check the two-evaluation bijections and the scaling action used in
    # the outer decoder. One component suffices for the product action.
    p,mul=field(k)
    K=range(p)
    times=range(1,p)
    pts=list(product(K,repeat=2))
    def val(t,a,b):return mul(a,t)^mul(b,mul(t,t))
    count=0
    for t in times:
        assert len({(mul(a,t),mul(b,mul(t,t))) for a,b in pts})==p*p
        assert len({(val(1,a,b),b) for a,b in pts})==p*p
        for s in times:
            if t==s:continue
            assert len({(val(t,a,b),val(s,a,b)) for a,b in pts})==p*p
            for a,b in pts:assert val(s,mul(a,t),mul(b,mul(t,t)))==val(mul(s,t),a,b)
            count+=1
    return count


if __name__=='__main__':
    print('interval positions and linked pairs',tuple(map(sum,zip(*(intervals(1<<j) for j in range(7))))),flush=True)
    print('cyclic joins, steps and linked pairs',tuple(map(sum,zip(*(cyclic(1<<j) for j in range(6))))),flush=True)
    for args in [(4,16,1,2),(5,16,1,2),(5,32,3,2)]:
        print('matrices, rival rows, isolated rows, columns',args,rivals(*args),flush=True)
    print('ordered nonzero curve pairs',sum(curves(k) for k in (2,3,4,5)),flush=True)
