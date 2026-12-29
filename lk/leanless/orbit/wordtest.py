"""Finite diagnostics for the two sum-of-squares inequalities.
Only integer numerators are compared. Nothing here is an LK rule.
"""
from itertools import product
from random import Random

def field(p,mod):
    def times(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a>=p:a^=mod
            b>>=1
        return r
    M=[[times(a,b) for b in range(p)] for a in range(p)]
    assert all(len(set(M[a]))==p for a in range(1,p))
    def ev(row,x):
        r=0
        for c in row[::-1]:r=M[r][x]^c
        return r
    return M,ev


def inner():
    p=4
    M,ev=field(p,7)
    K=range(p)
    coeffs=list(product(K,repeat=2))
    basis=[[1-2*(M[u][ev(c,y)]&1) for c in coeffs] for y,u in product(K,repeat=2)]
    g=[1]*16
    scores=[sum(col) for col in zip(*basis)]
    best=0
    for a in range(1<<16):
        if a:
            j=(a&-a).bit_length()-1
            g[j]*=-1
            scores=[s+2*g[j]*h for s,h in zip(scores,basis[j])]
        for i in range(2):
            W=[0]*4
            for c,s in zip(coeffs,scores):W[c[i]]=max(W[c[i]],s)
            n=sum(s*s for s in W)
            assert n<=2*(p*p)**2
            best=max(best,n)
    print('GF(4), all 65536 binary tables, two slots, max energy numerator',best,'over',p**4)


def recover(p,mod,r,d,tests):
    K=range(p)
    M,ev=field(p,mod)
    # P[s] is an evaluated word. Distinct polynomials give distinct words.
    words=[tuple(ev(c,x) for x in K) for c in product(K,repeat=d+1)]
    assert len(set(words))==len(words)
    coeffs=list(product(K,repeat=r+1))
    code={c:tuple(1-2*(M[u][ev(c,y)]&1) for y,u in product(K,repeat=2)) for c in coeffs}
    random=Random(1701+p)
    verified=guaranteed=ambiguous=0
    for sample in range(tests):
        actual=[random.choice(words) for _ in range(r+1)]
        threshold=random.choice((6,7)) if sample%2 else random.choice((1,2,3))
        # Threshold denominator 8. Flip no more than the permissible number of signs.
        bad=set(random.sample(range(p**3),random.randrange(1+(8-threshold)*p**3//16)))
        stats=[[] for _ in actual]
        for x,true in enumerate(zip(*actual)):
            g=[(-a if x*p*p+j in bad else a) for j,a in enumerate(code[true])]
            W=[[0]*p for _ in actual]
            for c,h in code.items():
                score=sum(a*b for a,b in zip(g,h))
                for i,z in enumerate(c):W[i][z]=max(W[i][z],score)
            for s,t in zip(stats,W):
                assert sum(a*a for a in t)<=(r+1)*p**4
                s.append(t)
        common=set(K)
        for word,S in zip(actual,stats):
            good=[P for P in words if 8*sum(W[z] for W,z in zip(S,P))>=threshold*p**3]
            assert word in good
            for P in good:
                B={x for x in K if any(Q!=P and Q[x]==P[x] for Q in good)}
                m=len(B)
                if m:
                    assert threshold**2*m*p<=64*(r+1)*d*(p+m)
                    ambiguous+=1
                if P==word:common-=B
                verified+=1
        if 2*(r+1)**2*d*64 < threshold**2*p:
            assert common
            guaranteed+=1
            x=min(common)
            for word,S in zip(actual,stats):
                result=[P for P in words if P[x]==word[x] and
                        8*sum(W[z] for W,z in zip(S,P))>=threshold*p**3]
                assert result==[word]
    print('GF(%s),'%p,tests,'rows,',verified,'good words,',ambiguous,'with ambiguity,',guaranteed,'guaranteed common decodes')


if __name__=='__main__':
    inner()
    recover(8,11,2,1,18)
    recover(16,19,1,1,24)
