"""Reconstruct statements directly in prefix syntax. No generator imports."""
from pathlib import Path
from functools import reduce
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Two-ranks'/'tools'))
from audit_prefix import Audit
from audit_binary import expand


class Syntax(Audit):
    def __init__(self):
        super().__init__()
        self.zero,self.one=self.mk('0'),self.mk('1')
    def variables(self,i,n):
        return [self.mk('v',j) for j in range(i,i+n)]
    def add(self,*xs):return reduce(lambda x,y:self.mk('+',x,y),xs)
    def mul(self,*xs):return reduce(lambda x,y:self.mk('*',x,y),xs)
    def sq(self,x):return self.mul(x,x)
    def double(self,x):return self.add(x,x)
    def inc(self,x):return self.add(x,self.one)
    def lt(self,x,y):return self.mk('<',x,y)
    def le(self,x,y):return -self.lt(y,x)
    def eq(self,x,y):return self.mk('=',x,y)
    def rel(self,x,y):return self.mk('R',x,y)
    def either(self,x,y):return self.mk('|',x,y)
    def both(self,x,y):return -self.either(-x,-y)
    def imp(self,x,y):return self.either(-x,y)
    def ex(self,x,f):return self.mk('E',x,f)
    def all(self,x,f):return -self.ex(x,-f)
    def every(self,x,n,f):return self.all(x,self.imp(self.lt(x,n),f))
    def some(self,x,n,f):return self.ex(x,self.both(self.lt(x,n),f))
    def fold(self,op,xs,f):
        for x in reversed(xs):f=op(x,f)
        return f
    def conj(self,*xs):return self.fold(self.both,xs[:-1],xs[-1])
    def close(self,xs,hs,r):return self.fold(self.all,xs,self.fold(self.imp,hs,r))

    def design(self):
        d,w=self.variables(145,2)
        A,B=self.variables(147,3),self.variables(150,3)
        u,i=self.variables(153,2)
        a,b,_,_,t=self.variables(140,5)
        lt,eq,add,mul=self.lt,self.eq,self.add,self.mul
        def value(A,x):return add(A[0],mul(x,add(A[1],mul(x,A[2]))))
        digits=eq(i,value(A,d))
        for v in reversed(A):digits=self.some(v,d,digits)
        ready=self.close([i],[lt(i,mul(d,self.sq(d)))],digits)
        terms=[*[lt(v,d) for v in A],lt(u,w)]
        width=self.close([*A,u],terms,lt(value(A,u),mul(d,self.sq(w))))
        meet=eq(value(A,t),value(B,t))
        cover=self.every(t,w,self.imp(meet,self.either(eq(t,a),eq(t,b))))
        two=self.some(a,w,self.some(b,w,cover))
        loc=self.close([*A,*B],[-eq(value(A,d),value(B,d))],two)
        return self.close([d,w],[lt(self.zero,d),lt(self.zero,w)],self.conj(ready,width,loc))

    def lookup(self):
        d,w=self.variables(145,2)
        A,B=self.variables(147,3),self.variables(150,3)
        n,x,y,t,_,_,c=self.variables(156,7)
        a,b=self.variables(163,2)
        u,v=self.variables(165,4),self.variables(169,4)
        add,mul,eq,lt=self.add,self.mul,self.eq,self.lt
        both,imp,R=self.both,self.imp,self.rel
        def forall(args,f):
            for i,limit in reversed(args):f=self.every(i,limit,f)
            return f
        def same(f,g):return both(imp(f,g),imp(g,f))
        def value(A,x):return add(A[0],mul(x,add(A[1],mul(x,A[2]))))
        def out(z):return R(add(n,n),z)
        xy=[(x,n),(y,n)]
        meet=eq(value(A,t),value(B,t))
        agree=imp(meet,same(R(x,t),R(y,t)))
        effect=same(R(add(n,x),t),R(add(n,y),t))
        local=forall(xy+[(t,w)],imp(agree,effect))
        output=forall(xy,imp(self.every(t,w,effect),imp(out(y),out(x))))
        two=add(self.one,self.one)
        cap=mul(two,mul(two,mul(two,two)))
        def encoded(z):return add(mul(two,add(mul(two,add(mul(two,z[3]),z[2])),z[1])),z[0])
        real=eq(c,encoded(u))
        for i in reversed(u):real=self.some(i,two,real)
        f,g=R(x,a),R(x,b)
        pairs=[(-f,-g),(f,-g),(-f,g),(f,g)]
        cases=[self.every(x,n,imp(both(*pair),same(eq(bit,self.one),out(x)))) for pair,bit in zip(pairs,v)]
        decodes=forall([(i,two) for i in v],imp(eq(c,encoded(v)),self.conj(*cases)))
        table=self.some(a,w,self.some(b,w,self.some(c,cap,both(real,decodes))))
        return self.close([d,w,*A,*B,n],[lt(self.zero,w),-eq(value(A,d),value(B,d)),local,output],table)

    def merge(self):
        z=self.zero
        add,mul,sq,inc,two=self.add,self.mul,self.sq,self.inc,self.double
        lt,le,eq=self.lt,self.le,self.eq
        h,k=self.variables(310,2)
        B,M,V,W,E=self.variables(315,5)
        q,p=sq(k),sq(sq(h))
        n=sq(p)
        j,=self.variables(330,1)
        hs=[lt(z,k),le(k,h)]

        def record(kind,t,xs):
            index=mul(inc(two(self.one)),t)
            for _ in range(kind):index=inc(index)
            value=reduce(lambda x,y:add(mul(x,B),y),xs)
            return self.rel(index,value)

        def table(kind,end,values,bump,law):
            x=self.variables(340,len(values))
            y=self.variables(350,len(values))
            d=self.variables(360,bump)
            def row(t,f):
                r=self.imp(record(kind,t,x),f)
                for a in reversed(x):r=self.all(a,self.imp(lt(a,B),r))
                return r
            hs.append(row(z,self.conj(*(eq(z,a) for a in x))))
            step=self.conj(record(kind,j,y),*law(*x,*y,*d))
            for a in reversed(y+d):step=self.some(a,B,step)
            hs.append(self.all(j,row(inc(j),step)))
            hs.extend([*(lt(a,B) for a in values),record(kind,end,values)])

        def weight(prev,now,x):
            return eq(add(prev,two(mul(k,x))),add(now,sq(x)))

        table(0,q,[M,V],1,lambda a,v,b,w,x:
              [le(x,k),eq(add(b,x),a),weight(w,v,x)])
        table(1,mul(n,q),[mul(n,M),add(mul(n,M),E),W],2,
              lambda a,c,w,u,s,v,m,b:
              [le(b,k),self.either(le(m,b),eq(b,k)),eq(add(u,m),a),
               eq(add(s,sq(m)),c),weight(v,w,b)])
        table(2,sq(M),[E],1,lambda a,b,x:
              [le(mul(q,x),add(n,mul(q,h,p))),eq(add(b,x),a)])
        return self.close([h,k,B,M,V,W,E],hs,le(mul(n,V),add(W,two(mul(n,q,k)))))


def check(name,root):
    if not __debug__:raise SystemExit('Enable Python assertions')
    a=Syntax()
    target=getattr(a,name)()
    assert not a.free[abs(target)]
    file=root/'statement.goal'
    assert a.read(file)==target,'statement mismatch'
    assert expand(file)==(root/'target.bin').read_bytes(),'binary mismatch'
    print(name,'statement and all binary goal tokens confirmed')


if __name__=='__main__':
    check(sys.argv[1],Path(sys.argv[2]))
