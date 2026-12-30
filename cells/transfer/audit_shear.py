"""Recognize a reading of the current digit using the high quotient."""
from audit_products import BitSyntax,Products
from audit_packing import Statement
from audit_representatives import Palette
import sys


class Shear:
    def __init__(self,a,N,t,palette,f):
        self.a,self.N,self.t,self.palette,self.f=a,N,t,palette,f
        self.p,self.q,self.B=f.p,f.q,f.B

    def evaluated(self,h,x,b,e):
        a=self.a
        z,r=a.variables(2564,2)
        top=a.add(a.mul(self.q,z),e)
        cut=a.eq(h,a.add(a.mul(self.t,top),r))
        return a.some(z,self.N,a.some(r,self.t,a.both(cut,self.palette.paint(x,z,b))))

    def index(self,x,u,d):
        a=self.a
        return a.add(a.mul(a.add(a.mul(x,self.p),u),self.q),d)

    def reading(self,h,s):
        a=self.a
        x,u,d,b,e=a.variables(2566,5)
        body=a.conj(a.eq(s,self.index(x,u,d)),self.evaluated(h,x,b,e),self.f.read(b,e,u,d))
        for v,n in [(e,self.q),(b,self.p),(d,self.q),(u,self.p),(x,self.p)]:body=a.some(v,n,body)
        return body

    def readable(self):
        a=self.a
        h,b,d,e=a.variables(8083,4)
        def at0(v):return self.reading(h,a.add(a.mul(b,self.q),v))
        only=a.every(e,self.q,a.imp(at0(e),a.eq(e,d)))
        goal=a.some(d,self.q,a.both(at0(d),only))
        return a.every(h,self.N,a.every(b,a.sq(self.p),goal))


class Audit(Statement):
    def __init__(self):
        super().__init__()
        self.args=self.variables(2603,8)
        N,t,r,q,k,B,base,addr=self.args
        self.bits=BitSyntax(self)
        self.prod=Products(self,self.bits,self.p,q,r,B,k,base)
        self.palette=Palette(self,N,addr)
        self.view=Shear(self,N,t,self.palette,self.prod)

    def parameters(self):return self.args

    def inputs(self):
        N,t,r,q,k,B,_,_=self.args
        return [self.bits.place(r,q),self.bits.place(k,B),self.lt(self.zero,t),
                self.palette.defined(),self.prod.defined()]

    def claim(self,part):
        assert part==self.view.readable()
        print('Each hole has exactly one digit at each field pair.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
