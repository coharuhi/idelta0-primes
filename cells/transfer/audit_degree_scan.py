"""Audit the nonzero and degree tests and the shifted scan."""
from audit_horner_scan import *


class Degrees(Horner):
    def degree(self,f,d):
        a=self.a
        j,k=a.variables(3079,2)
        zero=a.every(j,self.c,self.row(f,j,a.zero))
        high=a.every(k,self.c,a.imp(a.lt(d,k),self.row(f,k,a.zero)))
        return a.both(-zero,high)

    def vanishes(self,f,x):return self.evaluate(self.entry(f),x,self.a.zero)

    def constant(self):
        a=self.a
        f,x=a.variables(6703,2)
        none=a.every(x,self.p,-self.vanishes(f,x))
        return a.every(f,self.U,a.imp(self.degree(f,a.zero),none))

    def quotient(self):
        a=self.a
        f,x,d,g=a.variables(6703,4)
        w,=a.variables(3086,1)
        j,i=a.variables(3002,2)
        edge=self.bits.iff(self.digit(g,j,i),self.entry(w)(a.inc(j),i))
        shifted=a.every(j,self.c,a.every(i,self.v,edge))
        got=a.some(g,self.U,a.both(self.degree(g,d),shifted))
        trace=a.both(self.scan(self.entry(f),x,w,a.zero),self.row(w,a.zero,a.zero))
        goal=a.some(w,self.U,a.both(trace,got))
        law=a.close([],[self.degree(f,a.inc(d)),self.vanishes(f,x)],goal)
        return a.all(d,a.every(f,self.U,a.every(x,self.p,law)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Degrees(a,BitSyntax(a),*args)
    result=a.both(vec.constant(),vec.quotient())
    assert a.read(sys.argv[1])==a.close(args,[*vec.inputs(),vec.ops.axioms()],result)
    print('Nonzero constants have no root. At a root the shifted scan has lower degree and is nonzero.')
