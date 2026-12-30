"""Reconstruct the binary convolution, quotient relation, and all field laws."""
from audit_field_laws import Operations,BitSyntax,Syntax
from audit_xor_shift import Binary
import sys


class Polynomials(Operations):
    def __init__(self,a,f,p):
        super().__init__(a,BitSyntax(a),p,None,None,None,None,None)
        self.f=f
        self.dy=Binary(a).dy

    def leading(self,x,p):
        a=self.a
        return a.conj(self.dy(p),a.le(p,x),a.lt(x,a.double(p)))

    def digit(self,k,x):
        a=self.a
        q,=a.variables(3832,1)
        low=a.mul(a.double(k),q)
        inside=a.both(a.le(low,x),a.lt(x,a.mul(a.double(k),a.inc(q))))
        return a.some(q,a.inc(x),a.both(inside,a.le(a.add(low,k),x)))

    def upper(self,x):return self.a.double(self.a.inc(x))

    def graph(self,b,z,pred):
        a=self.a
        i,=a.variables(2611,1)
        n=self.upper(b)
        rule=self.bits.iff(self.digit(i,z),pred(i))
        return a.both(a.lt(z,n),a.every(i,n,a.imp(self.dy(i),rule)))

    def plus(self,x,y,z):
        return self.graph(self.a.add(x,y),z,lambda i:-self.bits.iff(self.digit(i,x),self.digit(i,y)))

    def times(self,x,y,z):
        a=self.a
        i,w=a.variables(2630,2)
        j,=a.variables(2640,1)
        def coeff(t):
            def term(k):
                pair=a.conj(a.eq(a.mul(k,j),t),self.digit(k,x),self.digit(j,y))
                return a.some(j,a.inc(t),pair)
            head=self.bits.iff(self.digit(a.one,w),term(a.one))
            parity=-self.bits.iff(self.digit(i,w),term(a.double(i)))
            tail=self.bits.iff(self.digit(a.double(i),w),parity)
            scan=a.both(head,a.every(i,t,a.imp(self.dy(i),tail)))
            return a.some(w,a.double(t),a.both(scan,self.digit(t,w)))
        return self.graph(a.mul(x,y),z,coeff)

    def divides(self,g,h):
        a=self.a
        x,=a.variables(2770,1)
        return a.some(x,self.upper(h),self.times(g,x,h))

    def irreducible(self,f):
        a=self.a
        g,=a.variables(2890,1)
        return a.both(a.lt(a.one,f),a.every(g,f,a.imp(a.lt(a.one,g),-self.divides(g,f))))

    def operation(self,op,x,y,z):
        if op=='+':return self.plus(x,y,z)
        a,f=self.a,self.f
        t,q=a.variables(3840,2)
        v,=a.variables(2750,1)
        decomp=a.both(self.times(f,q,v),self.plus(v,z,t))
        qr=a.some(v,self.upper(a.mul(f,q)),decomp)
        return a.some(t,self.upper(a.mul(x,y)),a.both(self.times(x,y,t),a.some(q,self.upper(t),qr)))

    def digit_law(self):
        a=self.a
        x,y,z,i=a.variables(3874,4)
        rhs=-self.bits.iff(self.digit(i,x),self.digit(i,y))
        return a.close([x,y,z,i],[self.plus(x,y,z),self.dy(i)],self.bits.iff(self.digit(i,z),rhs))

    def statement(self):
        a,f,p=self.a,self.f,self.p
        gs=[a.lt(a.one,p),self.leading(f,p),self.irreducible(f)]
        return a.both(a.close([f,p],gs,self.axioms()),self.digit_law())


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Polynomials(a,*a.variables(3860,2)).statement()
    print('Binary polynomial arithmetic, reduction, the complete field axioms and the addition digits confirmed.')
