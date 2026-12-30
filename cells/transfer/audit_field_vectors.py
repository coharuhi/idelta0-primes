"""Audit extraction, uniqueness, zero extension and a single update."""
from audit_field_laws import BitSyntax,Syntax,Operations
import sys


class Vectors:
    def __init__(self,a,bits,c,v,d,U,p):
        self.a,self.bits=a,bits
        self.c,self.v,self.d,self.U,self.p=c,v,d,U,p

    def inputs(self):
        a,b=self.a,self.bits
        return [a.lt(a.zero,self.v),b.place(self.d,self.U),
                a.lt(a.mul(self.v,self.c),self.d),b.place(self.v,self.p)]

    def digit(self,w,j,i):
        a=self.a
        return self.bits.bit(self.U,w,a.add(a.mul(self.v,j),i))

    def entry(self,w):
        a=self.a
        return lambda j,i:a.both(a.lt(j,self.c),self.digit(w,j,i))

    def read(self,source,j,x):
        a,b=self.a,self.bits
        i,=a.variables(1915,1)
        return a.every(i,self.v,b.iff(b.bit(self.p,x,i),source(j,i)))

    def row(self,w,j,x):return self.read(self.entry(w),j,x)

    def statement(self):
        a=self.a
        w,j,x,y=a.variables(3049,4)
        z,t,i=a.variables(3044,3)
        total=a.some(x,self.p,self.row(w,j,x))
        unique=a.close([],[self.row(w,j,x),self.row(w,j,y)],a.eq(x,y))
        single=a.every(x,self.p,a.every(y,self.p,unique))
        outside=a.imp(a.le(self.c,j),self.row(w,j,a.zero))
        keep=self.bits.iff(self.entry(z)(t,i),self.entry(w)(t,i))
        rest=a.every(t,self.c,a.imp(-a.eq(t,j),a.every(i,self.v,keep)))
        change=a.some(z,self.U,a.both(self.row(z,j,x),rest))
        writes=a.every(j,self.c,a.every(x,self.p,change))
        return a.all(w,a.both(a.all(j,a.conj(total,single,outside)),writes))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Vectors(a,BitSyntax(a),*args)
    assert a.read(sys.argv[1])==a.close(args,vec.inputs(),vec.statement())
    print('Field vectors admit unique zero-extended reads and arbitrary single updates.')
