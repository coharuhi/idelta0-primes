"""Reconstruct the colours as Horner evaluations of the hole's own bits."""
from audit_column_polynomial import *


class Painted(Columns):
    def source(self,X,h):
        a=self.a
        return lambda j,i:self.bits.bit(X,h,a.add(a.mul(self.v,j),i))

    def result(self,X,N,d):
        a=self.a
        q,x,t,f,s,z,h,k=a.variables(7772,8)
        def val(s,h,z):return self.evaluate(self.source(X,h),s,z)
        total=a.every(t,N,a.every(x,self.p,a.some(q,self.p,val(x,t,q))))
        def first(u):return a.both(val(s,u,z),-a.some(q,z,val(s,u,q)))
        eq=a.both(first(h),first(k))
        cover=a.every(s,self.p,a.every(z,self.p,a.imp(eq,self.vanishes(f,s))))
        cert=a.some(f,self.U,a.both(self.degree(f,d),cover))
        return a.both(total,a.every(h,N,a.every(k,N,a.imp(-a.eq(h,k),cert))))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    v=Painted(a,BitSyntax(a),*args)
    H,X,N,d=a.variables(3135,4)
    hs=[*v.inputs(),v.ops.axioms(),v.ops.xor(v.v),v.bits.place(H,X),a.le(N,X),
        a.le(H,a.mul(v.v,v.c)),a.le(v.c,d)]
    assert a.read(sys.argv[1])==a.close([*args,H,X,N,d],hs,v.result(X,N,d))
    print('Each hole has a colour at every field point. Distinct holes have the required root cover.')
