"""Audit only the final goal file of the rectangle proof.
Uses the syntax-only reader for the ordinary counter. No writer imports.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'lk/scaled/orbit'))
from claimcount import Audit


def audit(logfile,goalfile,depth='7'):
    depth=int(depth)
    assert __debug__
    reader=Audit()
    mk=reader.mk
    nodes=reader.nodes
    goal=reader.read(goalfile)
    V=lambda n:mk('v',n)
    O=mk('1')
    Z=mk('0')
    EQ=lambda a,b:mk('=',a,b)
    ADD=lambda a,b:mk('+',a,b)
    SUC=lambda a:ADD(a,O)
    MUL=lambda a,b:mk('*',a,b)
    LESS=lambda a,b:mk('<',a,b)
    LE=lambda a,b:-LESS(b,a)
    IMP=lambda a,b:mk('|',-a,b)
    BOTH=lambda a,b:-mk('|',-a,-b)
    FOR=lambda x,g:-mk('E',x,-g)
    ALL=lambda x,t,g:FOR(x,IMP(LESS(x,t),g))
    SOME=lambda x,t,g:mk('E',x,BOTH(LESS(x,t),g))

    def pair(k):
        assert k<0 and nodes[-k][0]=='|'
        return [-i for i in nodes[-k][1:]]
    def tail(k):
        assert k>0 and nodes[k][0]=='|'
        return nodes[k][2]
    def var(k):
        assert nodes[abs(k)][0]=='E'
        return nodes[abs(k)][1]
    def body(k):
        assert k<0
        return -nodes[-k][2]
    def consequent(k):return tail(body(k))
    def after(k):return pair(nodes[k][2])[1]
    def facts(k):
        arr=[]
        for i in range(4):
            a,k=pair(k)
            arr.append(a)
        return arr+[k]
    def conjunction(*fs):
        a=fs[-1]
        for x in reversed(fs[:-1]):a=BOTH(x,a)
        return a
    X,k,h,B,m,M,N=map(V,range(1900,1907))
    col=V(1930)
    d=O
    for _ in range(32):d=MUL(d,ADD(O,O))
    for _ in range(3):d=MUL(d,d)
    kt=k
    for _ in range(depth-2):kt=MUL(kt,kt)
    limit=MUL(kt,MUL(kt,kt))

    hypotheses=body(body(goal))
    log=-nodes[tail(hypotheses)][1]
    reader.log(reader.read(logfile),log)
    rest=tail(tail(tail(hypotheses)))
    for _ in range(3):rest=after(rest)
    one,each=pair(rest)
    columns,rects=pair(consequent(each))
    C=body(columns)
    T=consequent(rects)
    def parse(f,total,cap,weight,cols):
        a,b,c,d,e=facts(f)
        t=var(a)
        v=var(body(a))
        x=var(body(c))
        y=var(consequent(body(c)))
        i=var(e)
        z=var(d)
        j=var(tail(consequent(consequent(e))))
        w=var(tail(consequent(tail(consequent(consequent(e))))))
        extra=[t,v,x,y,i,z,j,w]
        assert len(set(extra+[X,k,h,B,m,M,N,col]))==16
        graph=after(body(a))
        assert reader.bounded[abs(graph)]
        expected=set([1900,1902,1903,1904,1905,*[nodes[r][1] for r in [t,v]]])
        expected.add(1930 if cols else 1906)
        assert reader.free[abs(graph)]==expected
        def call(s,r,y0=None):
            change={t:s,v:r}
            if y0 is not None:change[col]=y0
            return reader.change(graph,change)
        p0=FOR(t,SOME(v,B,graph))
        p1=FOR(t,ALL(x,B,IMP(call(t,x),LE(x,MUL(total,cap)))))
        p2=FOR(t,ALL(x,B,ALL(y,B,IMP(call(t,x),IMP(call(t,y),EQ(x,y))))))
        p3=ALL(z,B,IMP(call(Z,z),EQ(z,Z)))
        motion=IMP(call(SUC(i),z),ALL(j,B,IMP(call(i,j),ALL(w,B,IMP(weight(i,w),EQ(z,ADD(j,w)))))))
        p4=ALL(i,total,ALL(z,B,motion))
        assert f==conjunction(p0,p1,p2,p3,p4)
        counts=[0]
        size=[0]
        depth=[0]
        for op,*args in nodes[1:abs(graph)+1]:
            if op=='v':args=[]
            counts.append(int(op=='R')+sum(counts[abs(r)] for r in args))
            depth.append(int(op=='E')+max([depth[abs(r)] for r in args] or [0]))
            size.append(1+sum(size[abs(r)]+int(r<0) for r in args))
        idx=abs(graph)
        print('column' if cols else 'rectangle','bounded graph',size[idx]+int(graph<0),'symbols',
              depth[idx],'quantifier depth',counts[idx],'R occurrences')
        if not cols:assert counts[idx]==2
        return call

    def pulse(i,w):
        r=mk('R',i,col)
        return BOTH(IMP(r,EQ(w,O)),IMP(-r,EQ(w,Z)))
    C0=parse(C,M,O,pulse,True)
    parse(T,N,M,lambda i,w:C0(M,w,i),False)
    parts=FOR(M,IMP(LE(M,limit),BOTH(FOR(col,C),FOR(N,IMP(LE(N,limit),T)))))
    ans=SOME(h,k,SOME(B,X,SOME(m,SUC(B),BOTH(LESS(O,B),parts))))
    assert goal==FOR(X,FOR(k,IMP(LESS(Z,X),IMP(log,IMP(LE(d,k),ans)))))
    print(f'All graph occurrences match. The rectangle counts column totals for all M,N <= k^{3*2**(depth-2)}, k >= 2^256.')
    print('Here k is the floor binary logarithm of positive X. No restrictions on R.')


if __name__=='__main__':audit(*sys.argv[1:])
