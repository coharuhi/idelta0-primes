"""Independent statement reconstruction. Only syntax readers are imported."""
from audit import Syntax, expand
from pathlib import Path
import sys


def audit(file,pair=False,syntax=None):
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax() if syntax is None else syntax
    one,zero=a.one,a.zero
    two=a.double(one)
    sixteen=a.mul(two,a.mul(two,a.mul(two,two)))
    V=lambda i:a.variables(i,1)[0]
    X,H,U,w,d=a.variables(1900,5)
    A=a.variables(1905,3)
    B=a.variables(1910,3)
    eq,lt,plus,mul=a.eq,a.lt,a.add,a.mul
    both,imp,R=a.both,a.imp,a.rel
    def box(bind,f,op):
        for v,n in reversed(bind):f=op(v,n,f)
        return f
    def all_(bind,f):return box(bind,f,a.every)
    def some(bind,f):return box(bind,f,a.some)
    def iff(p,q):return both(imp(p,q),imp(q,p))

    # Obtain the logarithm from the assumptions, then compare it
    # to the reference graph including all binders and their occurrences.
    target=a.read(file)
    core=target
    for p in (X,H,U,w,d,*A):
        op,t,r=a.nodes[-core]
        assert op=='E' and t==p
        core=-r
    assert a.bounded[abs(core)]
    if pair:
        neg_place=a.nodes[core][1]
        log=-a.nodes[a.nodes[neg_place][1]][2]
    else:
        log=-a.nodes[a.nodes[core][2]][1]
    reference=Path(__file__).resolve().parents[1]/'Two-ranks/proofs/log_total_full.goal'
    a.log(a.read(reference),log)
    def place(i,y):
        z=V(7012)
        def hit(x):
            return both(lt(zero,x),a.change(log,{X:x,H:i}))
        return both(hit(y),a.every(z,y,-hit(z)))
    def fourth(y):return a.sq(a.sq(y))
    def read(bound,code,j,v,bit=False):
        p,q=V(7027),V(7026)
        unit=p if bit else fourth(p)
        k=plus(mul(two if bit else sixteen,q),v)
        bounds=both(a.le(mul(unit,k),code),lt(code,mul(unit,a.inc(k))))
        return a.some(p,bound,both(place(j,p),a.some(q,a.inc(code),bounds)))
    def bit(x,t):return read(U,x,t,one,True)
    def val(B,t):return plus(B[0],mul(t,plus(B[1],mul(t,B[2]))))
    def meet(t):return eq(val(A,t),val(B,t))
    def match(x,u):
        t=V(1915)
        patched=both(imp(meet(t),bit(x,t)),imp(-meet(t),R(t,val(B,t))))
        return a.every(t,w,iff(bit(u,t),patched))
    def positive(x):
        u=V(1916)
        return a.some(u,U,both(match(x,u),R(w,u)))
    x,u,v=V(1920),V(1922),V(1923)
    unique=a.every(v,U,imp(match(x,v),eq(u,v)))
    real=all_([(k,d) for k in B]+[(x,U)],a.some(u,U,both(match(x,u),unique)))

    code,j=V(1953),V(1954)
    B=a.variables(1960,3)
    def cover(B,x,y):
        t=V(144)
        return a.every(t,w,imp(eq(val(A,t),val(B,t)),a.either(eq(t,x),eq(t,y))))
    def where(B,x,y):
        b,m,n=V(141),V(1932),V(1935)
        def ok(x):return a.some(b,w,cover(B,x,b))
        first=both(ok(x),a.every(m,x,-ok(m)))
        last=both(cover(B,x,y),a.every(n,y,-cover(B,x,n)))
        return a.conj(eq(j,val(B,d)),first,last)
    def coords(B,x,y):return [(k,d) for k in B]+[(x,w),(y,w)]
    x=V(1973)
    l,h,v=V(1963),V(1964),V(1965)
    b=a.variables(1966,4)
    number=plus(mul(two,plus(mul(two,plus(mul(two,b[3]),b[2])),b[1])),b[0])
    lo,hi=bit(x,l),bit(x,h)
    tests=[a.conj(m,n,eq(k,one)) for k,(m,n) in zip(b,[(-lo,-hi),(lo,-hi),(-lo,hi),(lo,hi)])]
    either=a.either
    yes=either(tests[0],either(tests[1],either(tests[2],tests[3])))
    args=coords(B,l,h)+[(v,sixteen)]+[(k,two) for k in b]
    lookup=some(args,a.conj(where(B,l,h),read(X,code,j,v),eq(v,number),yes))
    # Verify the full subtree. No hidden predicate and no extra advice.
    assert a.free[abs(lookup)]=={1900,1902,1903,1904,1905,1906,1907,1953,1954,1973}
    def arithmetic(formula):
        seen=set()
        stack=[formula]
        while stack:
            i=abs(stack.pop())
            if i in seen:continue
            seen.add(i)
            op,*fields=a.nodes[i]
            assert op!='R'
            if op!='v':stack.extend(fields)
    arithmetic(lookup)
    B=a.variables(1970,3)
    direct=some([(k,d) for k in B],both(eq(j,val(B,d)),positive(x)))
    if not pair:
        correct=imp(-eq(val(A,d),j),a.every(x,U,iff(lookup,direct)))
        packed=a.some(code,fourth(X),a.every(j,H,correct))
        guards=[lt(zero,X),log,place(w,U),lt(zero,w),lt(zero,d),a.le(H,mul(d,a.sq(d)))]
        assert target==a.close([X,H,U,w,d,*A],guards,both(real,packed)),'wrong statement'
        print('Verified unique word, arithmetic-only lookup, all patterns and agreement with direct evaluation.')
    else:
        C,y,k,z,u,v=a.variables(2010,6)
        t=V(1915)
        bit_value=eq(k,one)
        here=eq(val(A,d),t)
        neighbor=a.change(lookup,{code:C,j:t,x:y})
        actual=some([(q,d) for q in B],both(eq(t,val(B,d)),positive(y)))
        def word(z,digit):
            return a.every(t,H,iff(read(X,z,t,one,True),digit))
        def select(s,r):
            return both(imp(here,s),imp(-here,r))
        def build(z):return word(z,select(bit_value,neighbor))
        unique=a.every(v,X,imp(build(v),eq(u,v)))
        total=all_([(C,fourth(X)),(y,U),(k,two)],a.some(u,X,both(build(u),unique)))
        arithmetic(total)
        assert a.free[abs(build(z))]=={1900,1901,1902,1903,1904,1905,1906,1907,2010,2011,2012,2013}
        beta=R(w,y)
        same=imp(iff(bit_value,beta),iff(build(z),word(z,actual)))
        flipped=imp(iff(bit_value,-beta),iff(build(z),word(z,select(-actual,actual))))
        packed=a.some(C,fourth(X),all_([(y,U),(k,two),(z,X)],both(same,flipped)))
        guards=[place(H,X),place(w,U),lt(zero,w),lt(zero,d),a.le(H,mul(d,a.sq(d))),
                *[lt(q,d) for q in A],lt(val(A,d),H)]
        assert target==a.close([X,H,U,w,d,*A],guards,a.conj(real,total,packed)),'wrong pair statement'
        # Expose only reconstructed formulas, after the exact comparison.
        if syntax is not None:
            return guards,real,total,build(z),word(z,actual),word(z,select(-actual,actual))
        print('Verified unique patched rows, total arithmetic word builder and both word equivalences.')
    print('Expanded goal:',(len(expand(file))-4)//2,'symbols')


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--pair',action='store_true')
    parser.add_argument('source',type=Path)
    parser.add_argument('binary',type=Path,nargs='?')
    args=parser.parse_args()
    audit(args.source,args.pair)
    if args.binary:args.binary.write_bytes(expand(args.source))
