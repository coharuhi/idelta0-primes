"""State the two-level error estimate from its local inequalities."""
import sys
from functools import reduce
if __package__:
    from .claimedit import *
    from .claimgram import expected as row_statement
else:
    from claimedit import *
    from claimgram import expected as row_statement


def extend(params,data,laws):
    B,L,p,s,d,Q=params
    I,X=names(1700,2)
    m,e,b=now=names(1702,3)
    m0,e0,b0=old=names(1705,3)
    n,k=names(1708,2)
    w,t,q1,q2,y,z=F=names(1710,6)
    a,u,c,h=G=names(1716,4)
    zero=('0',)
    sq=lambda a:mul(a,a)
    le=lambda a,b:neg(less(b,a))
    def forall(xs,f):return prefix(lambda x,r:universal(x,B,r),xs,f)
    def exists(xs,f):return prefix(lambda x,r:some(x,B,r),xs,f)
    def conj(*ps):return prefix(both,ps[:-1],ps[-1])
    def pack(*xs):return reduce(lambda v,w:plus(mul(v,B),w),xs)
    def tag(i,r,x,y):return data(up(dbl(key(key(i,r),x))),y)
    def state(i,r,t):return tag(i,r,zero,pack(*t))
    def inner(x,y):return tag(I,X,up(x),y)
    def outer(x,y):return data(dbl(x),y)
    fee=mul(L,sq(p))
    def term(f):
        if f==('v',1301):return fee
        if f[0]=='R':return inner(term(f[1]),term(f[2]))
        if f[0]=='v':return f
        return (f[0],*(term(q) for q in f[1:]))
    f=row_statement(True)
    for x in (B,('v',1301)):
        assert f[0]=='not' and f[1][:2]==('E',x)
        f=neg(f[1][2])
    grid=[]
    for _ in range(7):
        assert f[0]=='|'
        grid.append(term(neg(f[1])))
        f=f[2]
    all_grids=prefix(all_of,[I,X],conj(*grid))
    base=all_of(I,forall(now,implies(state(I,zero,now),both(eq(m,zero),eq(b,zero)))))
    cell=inner(up(dbl(key(n,n))),pack(*F))
    signed=inner(dbl(pack(k,a,u)),pack(c,h))
    idle=both(le(m,m0),le(e0,e))
    hit=both(le(m,up(m0)),le(plus(mul(Q,e0),mul(p,s)),mul(Q,e)))
    step=conj(state(I,X,old),cell,signed,eq(w,t),eq(plus(z,a),y),eq(plus(h,w),c),
              le(mul(u,sq(p)),sq(s)),le(b,plus(b0,w)),('|',idle,hit))
    prev=exists(old+[n,k]+F+G,step)
    move=prefix(all_of,[I,X],forall(now,implies(state(I,up(X),now),prev)))
    # Rebuild the endpoint condition of the outer grid from scratch.
    i,_,_,x,_,u,_,e,n,k=names(1410,10)
    m,t,_,_,y,z=F=names(1310,6)
    a,b,c,h=G=names(1220,4)
    addr=lambda i,j:dbl(key(i,j))
    gr=outer(up(addr(i,up(addr(n,n)))),pack(*F))
    cs=outer(up(addr(i,dbl(pack(k,a,b)))),pack(c,h))
    H=conj(outer(addr(i,p),u),le(x,plus(u,m)),gr,cs,eq(m,t),eq(plus(z,a),y),
           eq(plus(h,e),c),state(i,p,[m,e,b]))
    args=[u,n,k,*F,*G,e]
    laws[5]=all_of(i,forall([x],implies(outer(addr(up(i),p),x),exists(args,H))))
    laws.extend([base,move,all_grids])


if __name__=='__main__':
    if read(sys.argv[1])!=expected(extend):sys.exit('wrong two-level bound')
    print('Prefix edit missed with the inner energy inequality proved from a second set of grids')
