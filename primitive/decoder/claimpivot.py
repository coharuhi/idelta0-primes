"""Reconstruct the common-point theorem independently of the LK writer."""
from functools import reduce
import sys
if __package__:
    from .claimgram import expected as row_estimate
    from .claimcs import read
    from .claim import all_of,some,both,neg,less,implies,rel
else:
    from claimgram import expected as row_estimate
    from claimcs import read
    from claim import all_of,some,both,neg,less,implies,rel


def expected():
    var=lambda n:('v',n)
    names=lambda i,n:[var(j) for j in range(i,i+n)]
    B=var(1300)
    L,p,s,d,Q=names(1400,5)
    i,j,t,X,Y,U,V,e,n,k=names(1410,10)
    w=var(1422)
    plus=lambda x,y:('+',x,y)
    mul=lambda x,y:('*',x,y)
    dbl=lambda a:plus(a,a)
    sq=lambda a:mul(a,a)
    succ=lambda a:plus(a,('1',))
    eq=lambda a,b:('=',a,b)
    le=lambda a,b:neg(less(b,a))
    zero=('0',)
    addr=lambda a,b:dbl(plus(sq(plus(a,b)),a))
    W=lambda a,b,x:rel(addr(a,b),x)
    hit=lambda a,b:W(a,b,B)
    row=lambda a,b:rel(succ(addr(i,a)),b)
    def prefix(f,xs,p):
        for v in reversed(xs):p=f(v,p)
        return p
    def exist(xs,p):return prefix(lambda v,f:some(v,B,f),xs,p)
    def forall(xs,p):return prefix(lambda v,f:all_of(v,implies(less(v,B),f)),xs,p)
    def conj(*ps):return prefix(both,ps[:-1],ps[-1])
    K=dbl(mul(d,p))
    C=dbl(mul(mul(L,d),sq(Q)))
    # Unpack just the seven hypotheses, inserting the row index in each record.
    def specialize(f):
        if f==var(1301):return K
        if f[0]=='R':return row(specialize(f[1]),specialize(f[2]))
        if f[0]=='v':return f
        return (f[0],*(specialize(q) for q in f[1:]))
    def body(a,name):
        assert a[0]=='not' and a[1][:2]==('E',name)
        return neg(a[1][2])
    f=body(body(row_estimate(True),B),var(1301))
    assumptions=[]
    for _ in range(7):
        assert f[0]=='|'
        assumptions.append(specialize(neg(f[1])))
        f=f[2]
    grid=all_of(i,conj(*assumptions))
    F=names(1310,6)
    a,b,c,g=cs=names(1220,4)
    packed=reduce(lambda z,x:plus(mul(z,B),x),F)
    gram=row(succ(addr(n,n)),packed)
    norm=row(dbl(plus(mul(plus(mul(k,B),a),B),b)),plus(mul(c,B),g))
    fee=conj(W(i,p,U),le(X,plus(U,F[0])),gram,norm,eq(F[0],F[1]),eq(plus(F[5],a),F[4]),
             eq(plus(g,e),c),le(mul(F[0],mul(p,s)),mul(Q,e)),le(b,mul(mul(L,p),sq(s))))
    budget=all_of(i,forall([X],implies(W(succ(i),p,X),exist([U,n,k,*F,*cs,e],fee))))
    old=plus(X,V)
    new=plus(Y,U)
    delta=exist([U,V],conj(W(i,t,U),W(i,succ(t),V),le(old,new),
                             implies(hit(i,t),le(succ(old),new))))
    low=prefix(all_of,[i,t],forall([X,Y],implies(W(succ(i),t,X),implies(W(succ(i),succ(t),Y),delta))))
    side=all_of(t,forall([X],implies(W(zero,t,X),eq(X,zero))))
    base=forall([X],implies(W(L,zero,X),eq(X,zero)))
    previous=all_of(t,forall([Y],implies(W(L,succ(t),Y),exist([X],W(L,t,X)))))
    prem=[less(mul(L,C),p),less(zero,s),side,base,previous,budget,low,exist([X],W(L,p,X)),grid]
    end=some(w,p,all_of(j,implies(less(j,L),neg(hit(j,w)))))
    return prefix(all_of,[B,L,p,s,d,Q],prefix(implies,prem,end))


if __name__=='__main__':
    if read(sys.argv[1])!=expected():sys.exit('wrong common point theorem')
    print('Common point outside all marked rows, from local rectangular and square sum records')
