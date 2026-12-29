"""Read the commutation goal, independently of any proof generator.
Reconstruct it from the separately audited prefix laws and their transpose.
"""
from audit_rectangle import audit as rectangle,Audit
from functools import lru_cache
import sys


def audit(logfile,rectangle_goal,result):
    rectangle(logfile,rectangle_goal,4)
    assert __debug__
    reader=Audit()
    n=reader.nodes
    mk=reader.mk
    r=reader.read(rectangle_goal)
    target=reader.read(result)
    V=lambda i:mk('v',i)
    Z,O=mk('0'),mk('1')
    small=lambda x,y:mk('<',x,y)
    le=lambda x,y:-small(y,x)
    eq=lambda x,y:mk('=',x,y)
    suc=lambda x:mk('+',x,O)
    forall=lambda x,f:-mk('E',x,-f)
    imp=lambda a,b:mk('|',-a,b)
    both=lambda a,b:-mk('|',-a,-b)
    some=lambda x,t,f:mk('E',x,both(small(x,t),f))
    left=lambda a:-n[-a][1]
    right=lambda a:-n[-a][2]
    then=lambda a:n[a][2]
    body=lambda a:-n[-a][2]
    X,k,h0,B0,m0,M0,N0=[V(j) for j in range(1900,1907)]
    h,B,m,g,D,z=[V(j) for j in range(7050,7056)]
    M,N,a,b=[V(j) for j in (7080,7081,7085,7086)]
    start=body(body(r))
    cond=[]
    for j in range(3):
        cond.append(-n[start][1])
        start=then(start)
    laws=start
    for _ in range(3):laws=right(n[laws][2])
    foreach=body(right(laws))
    size=-n[foreach][1]
    all_cols=then(foreach)
    statement=then(body(right(all_cols)))
    ex=body(left(statement))
    v=n[ex][1]
    t=n[-left(statement)][1]
    formula=right(n[ex][2])
    @lru_cache(None)
    def swap(i):
        if i<0:return -swap(-i)
        op,*args=n[i]
        if op=='v':return i
        if op=='R':args.reverse()
        return mk(op,*map(swap,args))
    first={h0:h,B0:B,m0:m}
    second={h0:g,B0:D,m0:z}
    f=reader.change(laws,first)
    rev=reader.change(swap(laws),second)
    al=reader.change(formula,{**first,M0:M,N0:N,t:N,v:a})
    be=reader.change(swap(formula),{**second,M0:N,N0:M,t:M,v:b})
    assert reader.bounded[abs(al)] and reader.bounded[abs(be)]
    answer=forall(b,imp(small(b,D),imp(be,eq(a,b))))
    answer=forall(a,imp(small(a,B),imp(al,answer)))
    answer=forall(N,imp(reader.change(size,{M0:N}),answer))
    answer=forall(M,imp(reader.change(size,{M0:M}),answer))
    claim=both(f,both(rev,answer))
    for x,l in ((z,suc(D)),(D,X),(g,k),(m,suc(B)),(B,X),(h,k)):
        claim=some(x,l,claim)
    for c in reversed(cond):claim=imp(c,claim)
    assert target==forall(X,forall(k,claim))
    print('Exact double-counting goal confirmed. Two complete sets of prefix laws and equality of terminal counts.')


if __name__=='__main__':audit(*sys.argv[1:])
