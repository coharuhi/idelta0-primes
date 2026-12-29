"""Reconstruct the comparison goal from the already audited rectangle."""
from audit_rectangle import audit as rectangle,Audit
from functools import lru_cache
import sys


def audit(logfile,rectangle_goal,result):
    rectangle(logfile,rectangle_goal,4)
    sys.setrecursionlimit(10000)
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
    mul=lambda x,y:mk('*',x,y)
    add=lambda x,y:mk('+',x,y)
    suc=lambda x:add(x,O)
    forall=lambda x,f:-mk('E',x,-f)
    imp=lambda a,b:mk('|',-a,b)
    both=lambda a,b:-mk('|',-a,-b)
    some=lambda x,t,f:mk('E',x,both(small(x,t),f))
    left=lambda a:-n[-a][1]
    right=lambda a:-n[-a][2]
    then=lambda a:n[a][2]
    body=lambda a:-n[-a][2]
    X,k,h0,B0,m0,M0=[V(j) for j in range(1900,1906)]
    col=V(1930)
    M,N,a,b,d,i,t,u,v=[V(j) for j in range(7130,7139)]
    start=body(body(r))
    cond=[]
    for j in range(3):
        cond.append(-n[start][1])
        start=then(start)
    laws=start
    for _ in range(3):laws=right(n[laws][2])
    foreach=body(right(laws))
    size=-n[foreach][1]
    cols=body(left(then(foreach)))
    ex=body(left(cols))
    coeff=n[ex][1]
    idx=n[-left(cols)][1]
    formula=right(n[ex][2])
    @lru_cache(None)
    def turn(w,odd,swap):
        if w<0:return -turn(-w,odd,swap)
        op,*args=n[w]
        if op=='v':return w
        if op=='R':
            x,y=reversed(args) if swap else args
            return mk('R',suc(add(x,x)) if odd else add(x,x),y)
        return mk(op,*(turn(q,odd,swap) for q in args))
    def frame(odd,swap):
        return [V(j+7100+10*odd+3*swap) for j in range(3)]
    def bind(odd,swap):
        return dict(zip([h0,B0,m0],frame(odd,swap)))
    def side(odd):
        return both(*(reader.change(turn(laws,odd,s),bind(odd,s)) for s in (False,True)))
    def grid(odd,swap):
        w=N if swap else M
        return reader.change(turn(formula,odd,swap),
                             {**bind(odd,swap),M0:w,idx:w,coeff:v if odd else u,col:i})
    def test(width):
        return le(mul(a,u),add(mul(b,v),mul(d,width)))
    win=both(grid(False,False),both(grid(True,False),test(M)))
    win=some(i,N,some(u,frame(False,False)[1],some(v,frame(True,False)[1],win)))
    prior=test(N)
    for odd,q in ((True,v),(False,u)):
        prior=forall(q,imp(small(q,frame(odd,True)[1]),imp(grid(odd,True),prior)))
    prior=forall(i,imp(small(i,M),prior))
    claim=imp(reader.change(size,{M0:M}),imp(reader.change(size,{M0:N}),
          imp(small(Z,N),imp(prior,win))))
    for q in (d,b,a,N,M):claim=forall(q,claim)
    claim=both(side(False),both(side(True),claim))
    for odd in (True,False):
        for swap in (True,False):
            h,B,m=frame(odd,swap)
            claim=some(h,k,some(B,X,some(m,suc(B),claim)))
    for c in reversed(cond):claim=imp(c,claim)
    assert target==forall(X,forall(k,claim))
    print('Four prefix laws confirmed. A row inequality with arbitrary natural coefficients gives one column satisfying the corresponding inequality.')


if __name__=='__main__':audit(*sys.argv[1:])
