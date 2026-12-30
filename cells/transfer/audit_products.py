"""Audit the projected product permutation and the high-bit labels."""
from audit_place_products import Audit as BitSyntax,Syntax
import sys


class Products:
    def __init__(self,a,bits,p,q,r,B,k,base):
        self.a,self.bits=a,bits
        self.p,self.q,self.r,self.B,self.k,self.base=p,q,r,B,k,base

    def raw(self,b,u,v):
        a=self.a
        return a.rel(a.add(self.base,a.add(a.mul(b,self.p),u)),v)

    def product(self,b,u,v):
        a=self.a
        z,=a.variables(2500,1)
        return a.both(self.raw(b,u,v),-a.some(z,v,self.raw(b,u,z)))

    def each(self,args,n,f):
        for v in reversed(args):f=self.a.every(v,n,f)
        return f

    def defined(self):
        z,b,u=self.a.variables(2500,3)
        return self.each([b,u],self.p,self.a.some(z,self.p,self.raw(b,u,z)))

    def field(self,x,i):return self.bits.bit(self.p,x,i)
    def digit(self,x,i):return self.bits.bit(self.q,x,i)
    def diff(self,x,y,i):return self.bits.iff(self.field(x,i),self.field(y,i))

    def output(self,e,x,d):
        i,=self.a.variables(2503,1)
        xor=-self.bits.iff(self.digit(e,i),self.field(x,i))
        return self.a.every(i,self.r,self.bits.iff(self.digit(d,i),xor))

    def read(self,b,e,u,d):
        a=self.a
        x,=a.variables(2504,1)
        return a.some(x,self.p,a.both(self.product(b,u,x),self.output(e,x,d)))

    def label(self,b,c,u,v):
        a=self.a
        x,y,i=a.variables(2505,3)
        eq=self.bits.iff(self.bits.bit(self.B,v,i),-self.diff(x,y,a.add(self.r,i)))
        data=a.conj(self.product(b,u,x),self.product(c,u,y),a.every(i,self.k,eq))
        return a.some(x,self.p,a.some(y,self.p,data))

    def cancel(self):
        a=self.a
        b,c,u,v,x,y,z,w,i=a.variables(2508,9)
        same=self.bits.iff(self.diff(x,y,i),self.diff(z,w,i))
        hs=[-a.eq(b,c),self.product(b,u,x),self.product(c,u,y),self.product(b,v,z),
            self.product(c,v,w),a.every(i,a.add(self.r,self.k),same)]
        return self.each([b,c,u,v,x,y,z,w],self.p,a.close([],hs,a.eq(u,v)))

    def laws(self):
        a=self.a
        b,u,e,_,d=a.variables(2517,5)
        total=self.each([b,u],self.p,a.all(e,a.some(d,self.q,self.read(b,e,u,d))))
        b,u,e,f,d,g=a.variables(2537,6)
        claim=self.bits.iff(a.eq(e,f),a.eq(d,g))
        rule=a.close([],[self.read(b,e,u,d),self.read(b,f,u,g)],claim)
        perm=a.close([b,u],[],self.each([e,f,d,g],self.q,rule))
        b,c,u,_,_,v=a.variables(2526,6)
        labels=self.each([b,c,u],self.p,a.some(v,self.B,self.label(b,c,u,v)))
        b,c,u,v,e,f,d,g,L=a.variables(2544,9)
        hs=[-a.eq(b,c),self.read(b,e,u,d),self.read(c,f,u,d),self.read(b,e,v,g),
            self.read(c,f,v,g),self.label(b,c,u,L),self.label(b,c,v,L)]
        law=a.close([e,f,d,g,L],hs,a.eq(u,v))
        charge=self.each([b,c,u,v],self.p,law)
        return a.conj(total,perm,labels,charge)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    bits=BitSyntax(a)
    params=a.variables(2558,6)
    p,q,r,B,k,base=params
    f=Products(a,bits,*params)
    hs=[bits.place(r,q),bits.place(k,B),f.defined(),f.cancel()]
    assert target==a.close(params,hs,f.laws())
    print('Projected products, permutation of the digit, and high-bit multiplier labels confirmed.')
