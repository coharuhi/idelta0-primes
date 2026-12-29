"""Independent syntax audit of the row sum theorem. No generator imports."""
from functools import reduce
from pathlib import Path
import sys
if __package__:
    from .claimcs import read,expected as cauchy
    from .claim import all_of,some,both,neg,less,implies,rel
else:
    from claimcs import read,expected as cauchy
    from claim import all_of,some,both,neg,less,implies,rel

def expected(combine):
    def names(k,n):return [('v',j) for j in range(k,k+n)]
    B,K,i,j,x,y,h=names(1300,7)
    F,G,L,M=[names(k,6) for k in (1310,1320,1330,1340)]
    zero=('0',)
    plus=lambda x,y:('+',x,y)
    inc=lambda x:plus(x,('1',))
    mul=lambda x,y:('*',x,y)
    sq=lambda x:mul(x,x)
    dbl=lambda x:plus(x,x)
    eq=lambda x,y:('=',x,y)
    le=lambda x,y:neg(less(y,x))
    def wrap(f,xs,p):
        for v in reversed(xs):p=f(v,p)
        return p
    def exist(xs,p):return wrap(lambda v,f:some(v,B,f),xs,p)
    def forall(xs,p):return wrap(lambda v,f:all_of(v,implies(less(v,B),f)),xs,p)
    def gr(a,b,X):
        tag=inc(dbl(plus(sq(plus(a,b)),a)))
        return rel(tag,reduce(lambda q,u:plus(mul(q,B),u),X))
    def all4(a,b,X,f):return forall(X,implies(gr(a,b,X),f))
    def conj(*ps):return wrap(both,ps[:-1],ps[-1])
    zeros=conj(*(eq(u,zero) for u in F[2:]))
    left=all_of(j,all4(zero,j,F,zeros))
    bottom=all_of(i,all4(i,zero,F,zeros))
    def edge(r):
        old=gr(i,j,L)
        fee=le(plus(F[2+r],mul(K,L[r])),plus(L[2+r],mul(K,F[r])))
        witness=exist(L,both(old,fee))
        return wrap(all_of,[i,j],all4(i if r else inc(i),inc(j) if r else j,F,witness))
    def hi(q):return plus(G[q],L[q])
    def lo(q):return plus(F[q],M[q])
    local=conj(le(plus(lo(2),mul(h,sq(x))),hi(2)),
               le(plus(lo(3),mul(h,sq(y))),hi(3)),
               le(plus(hi(4),lo(5)),plus(plus(lo(4),hi(5)),mul(h,mul(x,y)))))
    down=exist(L+M+[h,x,y],conj(gr(i,j,L),gr(inc(i),j,M),local))
    square=wrap(all_of,[i,j],forall(F+G,implies(gr(i,inc(j),F),implies(gr(inc(i),inc(j),G),down))))
    premises=[left,bottom,edge(0),edge(1),square]
    if not combine:
        t=names(1350,1)[0]
        end=all_of(t,all4(t,t,F,implies(eq(F[0],F[1]),le(F[4],plus(F[5],mul(K,F[0]))))))
    else:
        premises+=cauchy(B)
        t,k=names(1351,2)
        a,b,c,d=entries=names(1220,4)
        number=plus(mul(plus(mul(k,B),a),B),b)
        row=rel(dbl(number),plus(mul(c,B),d))
        final=le(plus(sq(c),sq(d)),plus(mul(b,mul(K,F[0])),dbl(mul(c,d))))
        conditions=[gr(t,t,F),row,eq(F[0],F[1]),eq(plus(F[5],a),F[4])]
        end=wrap(all_of,[t,k],forall(F+entries,wrap(implies,conditions,final)))
    return wrap(all_of,[B,K],wrap(implies,premises,end))

if __name__=='__main__':
    combined=len(sys.argv)>2
    if read(sys.argv[1])!=expected(combined):sys.exit('wrong grid statement')
    print('Signed row sum inequality' if combined else 'Gram matrix bound', 'on arbitrary prefix records')
