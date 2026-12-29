#!/usr/bin/env python3
"""Independent finite tests for selected steps of the smaller encodings.
The final bound analysis traverses the actual uncompressed generator.
These tests do not establish the LK parameter hypothesis.
"""
import sys
from pathlib import Path
from itertools import product
from random import Random


def polynomial_division(a,mod):
    q=0
    while a.bit_length()>=mod.bit_length():
        k=a.bit_length()-mod.bit_length()
        a^=mod<<k
        q^=1<<k
    return q,a


def multiply(a,b):
    z=0
    while b:
        if b&1:z^=a
        a*=2
        b//=2
    return z


def spaced():
    for v,poly in [(2,7),(3,11),(4,19)]:
        p=1<<v
        L=p*p
        D=L**v
        def spread(a):
            return sum(L**i for i in range(v+1) if a>>i&1)
        vals=[spread(a) for a in range(p)]
        for a,w in enumerate(vals):
            assert w<D and w%(L-2)==a
        for a,b in product(range(p),repeat=2):
            q,r=polynomial_division(multiply(a,b),poly)
            assert q<p
            # Verify all candidates for the quotient of the multiplication.
            for c in range(p):
                for guess in range(p):
                    u=vals[a]*vals[b]+vals[guess]*spread(poly)+vals[c]+vals[r^c]
                    assert (all(u//(L**j)%2==0 for j in range(2*v+1)))==(guess==q)
            for c in range(p):
                for d in range(p):
                    u=vals[a]*vals[b]+vals[q]*spread(poly)+vals[c]+vals[d]
                    assert (all(u//(L**j)%2==0 for j in range(2*v+1)))==(d==(r^c))
    print('Spaced arithmetic passed over 4, 8 and 16 field elements.')


def game():
    # Exhaust every tape with two nonzero-index entries below six.
    # An increment may be negative. Two levels and either player can err.
    tapes=[(x,y-x) for x,y in product(range(6),repeat=2)]
    def test(weights,m):
        def answer(l,lower):
            return all(sum(reply)>=lower or any(x>y for x,y in zip(l,reply))
                       for reply in tapes)
        return any(sum(first)>=m and all(answer(pair,inc) for pair,inc in zip(weights,first))
                   for first in tapes)
    for w in product(range(2),repeat=4):
        for m in range(6):
            assert test((w[:2],w[2:]),m)==(sum(w)>=m)
    print('Two-level threshold game passed all 96 binary tests.')


def odd_game():
    # Exhaust all 3-level binary games with b=2. The radix is nine,
    # enough to store the true prefixes including the top total of 8.
    from functools import lru_cache
    tapes=[(x,y-x) for x,y in product(range(9),repeat=2)]
    @lru_cache(None)
    def first_reply(values,inc):
        return any(sum(row)>inc and all(x<=a for x,a in zip(row,values)) for row in tapes)
    @lru_cache(None)
    def second_cannot_refute(values,inc):
        return all(sum(row)>=inc or first_reply(values[:2],row[0]) or first_reply(values[2:],row[1])
                   for row in tapes)
    for w in product(range(2),repeat=8):
        for m in range(10):
            won=any(sum(row)>=m and second_cannot_refute(w[:4],row[0])
                    and second_cannot_refute(w[4:],row[1]) for row in tapes)
            assert won==(sum(w)>=m)
    print('All 2560 three-level threshold games passed, including negative increments.')


def route():
    rng=Random(464)
    for h in range(2,7):
        for J in range(1,8):
            width=12*h
            tg=9*h
            k=2*(h-1)
            offset=k+h*J
            sample=[rng.randrange(1<<width) for i in range(J+1)]
            def mask(j,t):
                value=0
                for l in range(J+1):
                    for q in range(width):
                        if not ((sample[l]>>q)&1):continue
                        if l==j and q<t:
                            if q<k:value ^= 1<<q
                            if j<J and k+tg<=q<k+tg+h:
                                value ^= 1<<(k+j*h+q-k-tg)
                        if j==l+1 and q>=t:
                            if q<k:value ^= 1<<q
                            if k<=q<k+tg:value ^= 1<<(offset+l*tg+q-k)
                return value
            ranks=(1<<k)-1
            prev=0
            for j in range(J+1):
                old=mask(j,0)
                assert old==prev
                for t in range(1,width+1):
                    cur=mask(j,t)
                    assert (cur^old).bit_count()<=1
                    old=cur
                r=sample[j]&ranks
                source=(sample[j]>>(k+tg))%(1<<h)
                label=(sample[j]>>k)%(1<<tg)
                assert old==r+((source<<(k+j*h)) if j<J else 0)
                prev=r+(label<<(offset+j*tg))
    print('Selected masks passed at every stage of 35 sample layouts.')


def ranges():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'cells'))
    import route as r
    r.install_route()
    r.init(None)
    j,t,m=r.V(100),r.V(101),r.V(105)
    # e means <= X^e. All non-displayed parameters below or equal to X.
    # The old and replacement words have at most 17H bits. At intended
    # arguments j,t,m each fit in one X.
    base={r.V(i):1 for i in range(1,107)}
    base.update({r.Big:1024,r.oldcode:17,r.replacement:17})
    def test(f):
        top=0
        count=0
        def power(k,ctx):
            op,*args=r.nodes[k]
            if op in ('0','1'):return 0
            if op=='v':return ctx[k]
            l,h=[power(x,ctx) for x in args]
            assert op in ('+','*')
            return l+h if op=='*' else max(l,h)+1
        def walk(u,ctx):
            nonlocal count,top
            op,x,y=r.nodes[abs(u)]
            if op=='|':
                walk(x,ctx)
                walk(y,ctx)
            elif op=='E':
                assert y<0
                _,guard,body=r.nodes[-y]
                assert guard<0 and r.nodes[-guard][0:2]==('<',x)
                limit=r.nodes[-guard][2]
                bound=power(limit,ctx)
                top=max(top,bound)
                count+=1
                assert bound<=2048
                walk(body,{**ctx,x:bound})
        walk(f,base)
        print(count,'bounded quantifier occurrences. Largest domain upper bound is X^%d <= X^2048.'%top)
    test(r.mask_table(j,t,m))
    test(r.game.flat_table(j,t,m))
    test(r.positive.direct(j,m))
    import low
    low.install_low()
    r.init(None)
    test(r.mask_table(j,t,m))
    import square
    square.install()
    r.init(None)
    test(square.square_table(j,t,m))


if __name__=='__main__':
    spaced()
    game()
    odd_game()
    route()
    ranges()
