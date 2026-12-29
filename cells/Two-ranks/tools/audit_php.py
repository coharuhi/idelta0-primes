"""Read the final statement without any LK generator code. Reconstruct the
whole PHP, including the length expression. Compare the log subformula to
the project's separate log-totality target, modulo an injective renaming.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'lk/scaled/orbit'))
from claimcount import Audit


def audit(logfile,phpfile,depth=4):
    assert __debug__
    reader=Audit()
    goal=reader.read(phpfile)
    ref=reader.read(logfile)
    nodes,mk=reader.nodes,reader.mk
    V=lambda n:mk('v',n)
    O=mk('1')
    EQ=lambda a,b:mk('=',a,b)
    ADD=lambda a,b:mk('+',a,b)
    SUC=lambda a:ADD(a,O)
    MUL=lambda a,b:mk('*',a,b)
    R=lambda a,b:mk('R',a,b)
    LESS=lambda a,b:mk('<',a,b)
    IMP=lambda a,b:mk('|',-a,b)
    BOTH=lambda a,b:-mk('|',-a,-b)
    FOR=lambda x,g:-mk('E',x,-g)
    ALL=lambda x,t,g:FOR(x,IMP(LESS(x,t),g))
    SOME=lambda x,t,g:mk('E',x,BOTH(LESS(x,t),g))
    M,n,X,j,i,k,y=[V(z) for z in (7000,7001,7002,7005,7011,7012,7018)]
    def left(f):return -nodes[-f][1]
    def right(f):return -nodes[-f][2]
    first_log=left(right(nodes[nodes[-nodes[-ref][2]][2]][2]))
    actual_log=left(right(nodes[-nodes[-goal][2]][2]))
    assert reader.free[abs(first_log)]=={1310,1311}
    assert reader.free[abs(actual_log)]=={7002,7005} and reader.bounded[abs(actual_log)]
    seen=set()
    rename={1310:7002,1311:7005}
    def check(a,b):
        if (a,b) in seen:return
        seen.add((a,b))
        if a==V(1310):
            assert b==SUC(X)
            return
        assert (a<0)==(b<0)
        op,*xs=nodes[abs(a)]
        op2,*ys=nodes[abs(b)]
        assert op==op2
        if op=='v':
            assert rename.setdefault(xs[0],ys[0])==ys[0]
        else:
            assert len(xs)==len(ys)
            for x,y0 in zip(xs,ys):check(x,y0)
    check(first_log,actual_log)
    assert len(set(rename.values()))==len(rename)
    lim=SUC(j)
    for _ in range(depth-2):lim=MUL(lim,lim)
    lim=MUL(lim,MUL(lim,lim))
    covered=ALL(i,M,SOME(y,n,R(i,y)))
    hit=SOME(i,M,SOME(k,M,SOME(y,n,BOTH(R(i,y),BOTH(R(k,y),-EQ(i,k))))))
    claim=FOR(n,IMP(-LESS(lim,n),FOR(M,IMP(LESS(n,M),IMP(covered,hit)))))
    assert goal==FOR(X,SOME(j,SUC(X),BOTH(actual_log,claim)))
    print('Exact goal confirmed. All X, some j<X+1 with log(X+1)=j, ordinary PHP for arbitrary M>n and n<=(j+1)^%d.'%(3*2**(depth-2)))


if __name__=='__main__':audit(*sys.argv[1:3],int(sys.argv[3]) if len(sys.argv)>3 else 4)
