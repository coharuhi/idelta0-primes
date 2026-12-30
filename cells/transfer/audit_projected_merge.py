"""Recognize the projected readings in place of arbitrary reading rows."""
from audit_numbered_merge import Audit as Previous
from audit_products import Products
from audit_fibers import Fibers
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.fields=self.variables(8120,3)
        k,B,field=self.fields
        self.prod=Products(self,self.windows,self.p,self.q,self.windows.layout.r,B,k,field)
        self.shear=Fibers(self,self.cells.N,self.args0[2],self.cells.palette,self.prod)

    def parameters(self):return [*super().parameters(),*self.fields]

    def inputs(self):
        k,B,field=self.fields
        w=self.windows
        match=self.change(w.hypotheses[0],{self.X:B,self.H:k})
        return [*super().inputs(),match,self.eq(self.mul(self.q,B),self.p),
                self.eq(self.mul(B,self.p),self.N)]

    def needs(self,row):return [self.prod.defined(),self.prod.cancel(),*super().needs(row)]

    def row_params(self):return [self.windows.layout.r,self.fields[2]]
    def reading(self,h,s):return self.shear.reading(h,s)
    def sample_data(self,word,data):return self.both(word,data)
    def conditions_at(self,j):return [self.pre_kept(j),self.post_kept(j)]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
