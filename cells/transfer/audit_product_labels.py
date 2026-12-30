"""Recognize fresh labels as the field point and high product difference."""
from audit_register import Register
from audit_enumeration import Enumeration,Branches,read_count
from audit_fibers import Fibers
from audit_products import BitSyntax,Products
from audit_branches import Audit as Previous
from audit_survivors import Binary
from audit_roots import Factors
import sys


class Audit(Register,Factors,Previous):
    def __init__(self):
        super().__init__()
        self.N,self.k,self.B0,self.field,self.codes,self.d,self.r=self.variables(2702,7)
        self.width,=self.variables(7470,1)
        self.M,=self.variables(4002,1)
        self.q=self.sq(self.K)
        self.S=self.mul(self.P,self.q)
        self.bits=BitSyntax(self)
        self.prod=Products(self,self.bits,self.p,self.q,self.width,self.B0,self.k,self.field)
        self.shear=Fibers(self,self.cell.N,self.t,self.cell.palette,self.prod)

    def parameters(self):
        return [*super().parameters(),self.x,self.b,self.t,self.N,self.k,self.B0,self.field,
                self.codes,self.d,self.r,self.width,self.degree,self.zeros]

    def inputs(self):
        a,b,c,d=self.frame()
        return [a,self.le(self.K,self.H),b,c,d,Binary(self).dy(self.t),
                self.bits.place(self.width,self.q),self.bits.place(self.k,self.B0),
                self.eq(self.mul(self.B0,self.p),self.N),self.cell.palette.separation(),
                self.prod.defined(),self.prod.cancel()]

    def reading(self,h,s):return self.shear.reading(h,s)

    def mark(self,i,j,s,z):
        x,u,d,v,h,k=self.variables(2680,6)
        slots=[(x,self.p),(u,self.p),(d,self.q),(v,self.B0),(h,self.cell.N),(k,self.cell.N)]
        data=self.conj(self.eq(s,self.shear.index(x,u,d)),self.eq(z,self.add(self.mul(self.B0,x),v)),
                       self.image(i,h),self.image(j,k),self.shear.collision(h,k,x,u,d),
                       self.shear.label(h,k,x,u,v))
        for y,n in reversed(slots):data=self.some(y,n,data)
        return data

    def claim(self,part):
        first,second,rest=self.unpair(part,3)
        f=self.cell
        f.read_count(first)
        graph=read_count(self,f,second)
        self.board=Enumeration(self,Branches(self,f,self.x,self.b,self.t),graph)
        i,j,p,x,u,d=self.variables(6780,6)
        old,z=self.variables(2686,2)
        s=self.shear.index(x,u,d)
        free=self.both(self.mark(i,j,s,z),-self.some(old,s,self.mark(i,j,old,z)))
        mark=self.imp(self.both(self.edge(s,i),self.edge(s,j)),self.some(z,self.N,free))
        entry=self.every(u,self.p,self.every(d,self.q,mark))
        outside=self.every(x,self.p,self.imp(-self.vanishes(p,x),entry))
        cover=self.some(p,self.codes,self.both(self.at_degree(p,self.d),outside))
        final=graph(self.board.limit,self.M,self.x,self.b,self.t)
        result=self.every(j,self.M,self.every(i,j,cover))
        assert rest==self.every(self.M,self.B,self.imp(final,result))
        print('The product labels are fresh for the actual numbered incidence table.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
