"""Audit the recurrence, coefficient order and implicit terminal state."""
from audit_field_vectors import *
import sys


class Horner(Vectors):
    def __init__(self,*args):
        super().__init__(*args)
        self.ops=Operations(self.a,self.bits,self.p,None,None,None,None,None)

    def fuse(self,x,u,v,r):
        a=self.a
        q,=a.variables(3058,1)
        return a.some(q,self.p,a.both(self.ops.raw(x,v,q),self.ops.operation('+',u,q,r)))

    def scan(self,src,x,w,k):
        a,p=self.a,self.p
        u,v,r,j=a.variables(3059,4)
        hs=[self.read(src,j,u),self.row(w,a.inc(j),v),self.row(w,j,r)]
        local=a.close([],hs,self.fuse(x,u,v,r))
        step=self.ops.each([u,v,r],p,local)
        return a.every(j,self.c,a.imp(a.le(k,j),step))

    def evaluate(self,src,x,r):
        a=self.a
        w,=a.variables(3063,1)
        return a.some(w,self.U,a.both(self.scan(src,x,w,a.zero),self.row(w,a.zero,r)))

    def theorem(self,src):
        a,p=self.a,self.p
        x,r,s=a.variables(3076,3)
        v,=a.variables(3068,1)
        val=lambda t:self.evaluate(src,x,t)
        uniq=self.ops.each([r,s],p,a.close([],[val(r),val(s)],a.eq(r,s)))
        return a.every(x,p,a.both(a.some(v,p,val(v)),uniq))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Horner(a,BitSyntax(a),*args)
    assert a.read(sys.argv[1])==a.close(args,[*vec.inputs(),vec.ops.axioms()],vec.theorem(a.rel))
    print('Horner evaluation is total and single-valued for arbitrary coefficient bits.')
