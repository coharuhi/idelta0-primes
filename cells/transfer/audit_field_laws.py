"""Identify the field axioms, the binary addition rule and product laws."""
from audit_products import BitSyntax,Products,Syntax
import sys


class Operations(Products):
    def operation(self,op,x,y,z):
        a,p=self.a,self.p
        address=a.add(a.mul(p,a.add(a.mul(p,z),y)),x)
        key=a.inc(a.double(address))
        return a.rel(p,key if op=='+' else a.inc(key))

    def raw(self,b,u,v):return self.operation('*',b,u,v)

    def axioms(self):
        a,p=self.a,self.p
        x,y,z,w=a.variables(700,4)
        l,m,n,o,t=a.variables(710,5)
        A=lambda x,y,z:self.operation('+',x,y,z)
        M=self.raw
        def law(xs,hs,eq):return self.each(xs,p,a.close([],hs,eq))
        facts=[a.lt(a.one,p)]
        for op in (A,M):
            facts.append(self.each([x,y],p,a.some(z,p,op(x,y,z))))
            facts.append(law([x,y,z,w],[op(x,y,z),op(x,y,w)],a.eq(z,w)))
        for op,v,unit in [(A,a.zero,x),(A,x,a.zero),(M,a.zero,a.zero),(M,a.one,x)]:
            facts.append(law([x,l],[op(x,v,l)],a.eq(l,unit)))
            if v in (x,a.one):
                facts.append(law([x,y,l,m],[op(x,y,l),op(y,x,m)],a.eq(l,m)))
                hs=[op(x,y,l),op(l,z,m),op(y,z,n),op(x,n,o)]
                facts.append(law([x,y,z,l,m,n,o],hs,a.eq(m,o)))
        dist=[A(y,z,l),M(x,l,m),M(x,y,n),M(x,z,o),A(n,o,t)]
        facts.append(law([x,y,z,l,m,n,o,t],dist,a.eq(m,t)))
        facts.append(a.every(x,p,a.imp(-a.eq(x,a.zero),a.some(y,p,M(x,y,a.one)))))
        return a.conj(*facts)

    def xor(self,v):
        a=self.a
        x,y,z,i=a.variables(3033,4)
        bit=self.bits.iff(self.field(z,i),-self.diff(x,y,i))
        rule=a.imp(self.operation('+',x,y,z),a.every(i,v,bit))
        return self.each([x,y,z],self.p,rule)


def statement(a):
    p,r,k=a.variables(3037,3)
    v=a.add(r,k)
    bits=BitSyntax(a)
    f=Operations(a,bits,p,None,r,None,k,None)
    gs=[bits.place(v,p),f.axioms(),f.xor(v)]
    return a.close([p,r,k],gs,a.both(f.defined(),f.cancel()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==statement(a)
    print('Projected product totality and cancellation follow from the listed field and bit laws.')
