"""Reconstruct every parameter, record, increment and conclusion in
the four finite-table statements. Does not import any LK writer."""
from audit_prefix import Audit
from pathlib import Path
from functools import reduce
import sys


def check(root):
    assert __debug__
    reader=Audit()
    mk=reader.mk
    V=lambda i:mk('v',i)
    names=lambda i,n:[V(q) for q in range(i,i+n)]
    Z,O=mk('0'),mk('1')
    lt=lambda x,y:mk('<',x,y)
    le=lambda x,y:-lt(y,x)
    eq=lambda x,y:mk('=',x,y)
    mul=lambda x,y:mk('*',x,y)
    add=lambda x,y:mk('+',x,y)
    prod=lambda *args:reduce(mul,args)
    sums=lambda *args:reduce(add,args)
    suc=lambda x:add(x,O)
    sq=lambda x:mul(x,x)
    two=lambda x:add(x,x)
    four=lambda x:two(two(x))
    A=lambda x,f:-mk('E',x,-f)
    imp=lambda a,b:mk('|',-a,b)
    both=lambda a,b:-mk('|',-a,-b)
    def chain(op,items,f):
        for i in reversed(items):f=op(i,f)
        return f
    conj=lambda *args:chain(both,args[:-1],args[-1])
    B=V(315)
    j=V(330)
    def record(k,i,*xs):
        key=mul(suc(two(O)),i) if three else four(i)
        for _ in range(k):key=suc(key)
        packed=reduce(lambda a,b:add(mul(a,B),b),xs)
        return mk('R',key,packed)
    def laws(k,current,changes,base,condition):
        bound=lambda x,f:A(x,imp(lt(x,B),f))
        some=lambda x,f:mk('E',x,both(lt(x,B),f))
        def row(i,f):return chain(bound,current,imp(record(k,i,*current),f))
        return [row(Z,base),A(j,row(suc(j),chain(some,changes,condition)))]
    def terminal(k,n,extras,pos,last,rule):
        cur=names(340,n)
        old=names(350,n)
        new=names(360,extras)
        base=conj(*(eq(Z,x) for x in cur))
        step=conj(record(k,j,*old),*rule(*cur,*old,*new))
        output=laws(k,cur,old+new,base,step)
        if last is not None:output.extend([*(lt(x,B) for x in last),record(k,pos,*last)])
        return output
    def verify(name,args,conditions,result):
        statement=reader.read(root/name/'statement.goal')
        formula=chain(imp,list(dict.fromkeys(conditions)),result)
        expected=chain(A,args,formula)
        if statement!=expected:
            x,y=statement,expected
            path=''
            while x!=y and x*y>0:
                u,v=reader.nodes[abs(x)],reader.nodes[abs(y)]
                if u[0]!=v[0] or len(u)!=3:break
                k=1 if u[1]!=v[1] else 2
                path+=str(k)
                x,y=u[k],v[k]
            raise ValueError((name,path,x,y,reader.nodes[abs(x)],reader.nodes[abs(y)]))
        print(name,'all table laws, terminal data and conclusion confirmed.')
    three=True
    args=names(310,10)
    q,K,P,T,U,B,M,V0,W,E=args
    pay=lambda a,b,x:eq(add(a,two(mul(K,x))),add(b,sq(x)))
    hs=[lt(Z,q),le(prod(U,q,K),P),le(mul(q,T),add(P,U))]
    hs+=terminal(0,2,1,q,[M,V0],lambda a,v,b,w,x:
           [le(x,K),eq(add(b,x),a),pay(w,v,x)])
    hs+=terminal(1,3,2,mul(P,q),[mul(P,M),add(mul(P,M),E),W],
           lambda a,c,w,u,s,v,m,b:[le(b,K),mk('|',le(m,b),eq(b,K)),
                   eq(add(u,m),a),eq(add(s,sq(m)),c),pay(v,w,b)])
    hs+=terminal(2,1,1,sq(M),[E],lambda a,b,x:[le(x,T),eq(add(b,x),a)])
    verify('merge',args,hs,le(mul(P,V0),add(W,two(prod(P,q,K)))))
    three=False
    p,d,e=names(310,3)
    m,s,z=names(316,3)
    hs=[lt(Z,p)]
    hs+=terminal(0,1,1,p,[m],lambda a,b,x:
                 [le(mul(suc(e),two(sq(p))),two(mul(e,x))),eq(add(b,x),a)])
    hs+=terminal(1,2,2,two(sq(p)),[m,s],lambda g,h,i,k,a,b:
                 [eq(add(a,b),p),eq(add(i,a),g),eq(sums(k,sq(a),sq(b)),h)])
    hs+=terminal(2,2,2,sq(p),[s,z],lambda g,h,i,k,x,c:
                 [le(two(x),add(two(mul(p,add(p,d))),mul(c,two(sq(p))))),
                  eq(add(i,x),g),eq(add(k,c),h)])
    hs+=terminal(3,1,1,p,[z],lambda a,b,x:[le(x,d),eq(add(b,x),a)])
    verify('agree',[p,d,e,B,m,s,z],hs,le(p,two(prod(d,e,e))))
    for version in ('sampling','bridge'):
        if version=='bridge':
            P,N,t,D,F,K,C,U,W,X,Y=names(490,11)
            args=[P,N,t,D,F,B,K,C,U,W,X,Y]
            budget=le(mul(K,add(four(prod(N,t,D)),two(prod(P,F)))),mul(N,C))
        else:
            P,t,D,K,C,U,W=names(450,7)
            N,F=P,D
            args=[P,t,D,B,K,C,U,W]
            budget=le(prod(K,P,add(four(t),two(O)),D),C)
        hs=[lt(Z,N),budget]
        x,y,a,b,c,d=names(460,6)
        hs+=laws(0,[x,y],[a,b,c,d],le(x,y),conj(
             record(0,j,a,c),record(0,j,b,d),le(two(x),sums(a,b,two(D))),
             le(add(c,d),sums(y,y,two(D)))))
        c,d,u,v,a,b,x,y=names(470,8)
        hs+=laws(1,[c,d,u,v],[a,b,x,y],both(eq(Z,u),eq(Z,v)),conj(
             record(1,j,c,d,a,b),record(0,t,c,x),record(0,t,y,d),
             eq(add(a,x),u),eq(add(b,y),v)))
        hs+=terminal(2,2,2,None,None,lambda g,h,i,k,x,y:
                     [le(x,add(y,two(F))),eq(add(i,x),g),eq(add(k,y),h)])
        if version=='bridge':
            hs.extend([*(lt(a,B) for a in [U,W,X,Y]),record(1,N,U,W,X,Y),record(2,P,X,Y)])
        else:
            u,v,a,b,c,d,x,y=names(480,8)
            hs+=laws(3,[u,v],[a,b,c,d,x,y],both(eq(Z,u),eq(Z,v)),conj(
                 record(3,j,a,b),record(1,P,c,d,x,y),record(2,P,x,y),
                 eq(add(a,c),u),eq(add(b,d),v)))
            hs.extend([lt(U,B),lt(W,B),record(3,P,U,W)])
        verify(version,args,hs,le(mul(K,U),add(mul(K,W),C)))


if __name__=='__main__':check(Path(sys.argv[1]))
