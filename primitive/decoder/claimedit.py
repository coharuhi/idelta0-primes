"""State the address and error theorems directly as first-order formulas.
Only the independent goal readers and the common point hypotheses are reused.
"""
import sys
if __package__:
    from .claimcs import read
    from .claim import all_of,some,both,neg,less,implies,rel
    from .claimpivot import expected as point_statement
else:
    from claimcs import read
    from claim import all_of,some,both,neg,less,implies,rel
    from claimpivot import expected as point_statement


def names(n,m):return [('v',k) for k in range(n,n+m)]
def plus(x,y):return ('+',x,y)
def mul(x,y):return ('*',x,y)
def eq(x,y):return ('=',x,y)
def dbl(x):return plus(x,x)
def up(x):return plus(x,('1',))
def key(x,y):return plus(mul(plus(x,y),plus(x,y)),x)
def universal(x,b,f):return all_of(x,implies(less(x,b),f))
def prefix(f,xs,p):
    for x in reversed(xs):p=f(x,p)
    return p


def dy(t):
    a,b,u=names(240,3)
    even=some(u,up(a),eq(dbl(u),a))
    q=implies(eq(mul(a,b),t),implies(less(('1',),a),even))
    return both(less(('0',),t),universal(a,up(t),universal(b,up(t),q)))


def diagonal(B,L,atom):
    c,k,u,v,z,h,w=names(402,7)
    d,l,i,j=names(600,4)
    place=lambda x,t:atom(x,plus(B,t))
    graph=lambda a,k,t:atom(plus(mul(k,B),a),t)
    full=lambda f:universal(d,up(B),implies(dy(d),f))
    pair=lambda f:universal(i,L,universal(j,L,f))
    total=full(some(j,L,place(d,j)))
    unique=full(pair(implies(place(d,i),implies(place(d,j),eq(i,j)))))
    strict=full(universal(l,d,implies(dy(l),pair(implies(place(l,i),implies(place(d,j),less(i,j)))))))
    right=implies(graph(c,k,u),implies(graph(c,k,v),eq(u,v)))
    func=universal(c,B,universal(k,up(L),implies(dy(k),universal(u,B,universal(v,B,right)))))
    prior=universal(h,k,implies(dy(h),universal(w,B,implies(graph(c,h,w),graph(z,h,w)))))
    missed=neg(some(z,B,both(graph(z,k,u),prior)))
    out=some(c,B,some(k,up(L),both(dy(k),some(u,B,missed))))
    hs=[less(('1',),B),less(('1',),L),dy(L),dy(B),total,unique,strict,func]
    return hs,out,graph,place


def ordered():
    B,L=names(400,2)
    hs,end,_,_=diagonal(B,L,rel)
    return prefix(all_of,[B,L],prefix(implies,hs,end))


def expected(extra=None):
    M,H=names(1590,2)
    B=('v',1300)
    L,p,s,d,Q=names(1400,5)
    c,k,u,a,b,j,w,t,y,i=names(1600,10)
    hs,_,graph,place=diagonal(M,H,lambda x,y:rel(dbl(x),y))
    hs.append(universal(j,up(H),implies(dy(j),some(i,L,place(j,i)))))
    edit=key(key(c,k),key(u,a))
    def family(x,v):return rel(up(dbl(key(edit,x))),v)
    def offer(t,b):return family(dbl(t),b)
    def mark(i,t):
        update=both(place(k,i),neg(graph(b,k,u)))
        lost=some(w,M,both(graph(c,j,w),neg(graph(b,j,w))))
        older=some(j,k,both(dy(j),both(place(j,i),lost)))
        return some(b,M,both(offer(t,b),('|',update,older)))
    request=universal(t,p,some(b,M,offer(t,b)))
    def insert(q):
        if q[0]=='R':
            if q[2]==B:
                I,T=('v',1410),('v',1412)
                if q[1]!=dbl(key(I,T)):raise ValueError('mark on unexpected arguments')
                return mark(I,T)
            x=q[1] if extra is None else dbl(q[1])
            return family(up(dbl(x)),q[2])
        if q[0]=='v':return q
        return (q[0],*(insert(r) for r in q[1:]))
    params=[B,L,p,s,d,Q]
    f=point_statement()
    for x in params:
        if f[0]!='not' or f[1][:2]!=('E',x):raise ValueError('unexpected parameter')
        f=neg(f[1][2])
    laws=[]
    for _ in range(9):
        if f[0]!='|':raise ValueError('unexpected premise')
        laws.append(insert(neg(f[1])))
        f=f[2]
    if extra:extra(params,lambda x,y:family(up(dbl(x)),y),laws)
    hs+=laws[:2]
    evidence=both(request,prefix(both,laws[2:-1],laws[-1]))
    end=some(c,M,some(k,up(H),both(dy(k),some(u,M,all_of(a,neg(evidence))))))
    return prefix(all_of,[M,H]+params,prefix(implies,hs,end))


if __name__=='__main__':
    if read(sys.argv[1])!=ordered():sys.exit('wrong ordered row theorem')
    if read(sys.argv[2])!=expected():sys.exit('wrong error theorem')
    print('Prefix edit missed despite candidate rows with local error bounds')
