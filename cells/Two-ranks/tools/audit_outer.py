"""Verify the consequent and the parameter interface around the literal
cell predicate. The semantics of that predicate are not assumed as a rule.
No proof generator is imported.
"""
from pathlib import Path
from audit_rectangle import Audit
import sys


def audit(targetfile,condition,proofgoal,degree='3'):
    assert __debug__
    reader=Audit()
    n=reader.nodes
    mk=reader.mk
    V=lambda i:mk('v',i)
    Z,O=mk('0'),mk('1')
    small=lambda x,y:mk('<',x,y)
    le=lambda x,y:-small(y,x)
    eq=lambda x,y:mk('=',x,y)
    mul=lambda x,y:mk('*',x,y)
    add=lambda x,y:mk('+',x,y)
    suc=lambda x:add(x,O)
    forall=lambda x,f:-mk('E',x,-f)
    imp=lambda a,b:mk('|',-a,b)
    both=lambda a,b:-mk('|',-a,-b)
    some=lambda x,t,f:mk('E',x,both(small(x,t),f))
    all0=lambda x,t,f:forall(x,imp(small(x,t),f))
    atom=lambda a,b:mk('R',a,b)
    N,x,y,v=[V(i) for i in [141,142,143,144]]
    M=add(N,N)
    cover=all0(x,M,some(v,N,atom(x,v)))
    collision=some(x,M,some(y,M,some(v,N,both(atom(x,v),both(atom(y,v),-eq(x,y))))))
    target=forall(N,imp(small(Z,N),imp(cover,collision)))
    assert reader.read(targetfile)==target
    availability=reader.read(condition)
    goal=reader.read(proofgoal)
    assert goal==imp(availability,target)
    then=lambda a:n[a][2]
    body=lambda a:-n[-a][2]
    p,K,J,w,B,C,g=[V(i) for i in (5,9,12,16,26,32,33)]
    assert degree in ('2','3')
    U=mul(p,p) if degree=='2' else mul(mul(p,p),p)
    j,t,z,m=[V(i) for i in (100,101,106,105)]
    block=then(body(availability))
    params=[]
    while block>0 and n[block][0]=='E':
        params.append(n[block][1])
        block=n[block][2]
    assert len(params) in (33,49)
    assert params==[V(i) for i in range(2,len(params)+2)]
    item=block
    for _ in range(5):item=-n[-item][2]
    flip=-n[-item][1]
    core=body(body(body(flip)))
    table=-n[then(then(then(core)))][1]
    assert reader.bounded[abs(table)] and {100,101,106,141}<=reader.free[abs(table)]
    polarity=[(0,0)]
    def at(k):return polarity[k] if k>0 else tuple(reversed(polarity[-k]))
    for op,*args in n[1:abs(table)+1]:
        if op=='v':args=[]
        polarity.append(tuple(sum(at(u)[i] for u in args)+int(op=='R' and i==0) for i in (0,1)))
    assert at(table)==(1,0)
    def score(l,s,u):
        return reader.change(table,{k:v0 for k,v0 in [(j,l),(t,s),(z,u)] if k!=v0})
    def advance(l,s,l1,s1,loss):
        return imp(score(l,s,z),some(m,B,both(score(l1,s1,m),le(mul(K,z),add(mul(K,m),loss)))))
    sweep=forall(j,forall(t,forall(z,imp(le(j,J),imp(small(t,w),
          imp(small(z,B),advance(j,t,j,suc(t),C)))))))
    cross=forall(j,forall(z,imp(small(j,J),imp(small(z,B),advance(j,w,suc(j),Z,add(U,U))))))
    end=forall(z,imp(small(z,B),imp(score(J,w,z),le(add(mul(K,z),mul(g,U)),mul(K,U)))))
    f=end
    for q in reversed([small(Z,U),small(U,B),le(mul(w,C),U),small(suc(mul(suc(add(O,O)),J)),g),
                       imp(cover,imp(-collision,score(Z,Z,U))),sweep,imp(-collision,cross)]):
        f=both(q,f)
    for q in reversed(params):f=mk('E',q,f)
    assert availability==forall(N,imp(small(Z,N),f))
    print('Exact implication verified. Eight interface clauses, one bounded score graph with one positive R, denominator p^%s. Consequent is doubling for a free relation.'%degree)


if __name__=='__main__':audit(*sys.argv[1:])
