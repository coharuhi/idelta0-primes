"""Identify the same field graph in every product and polynomial test."""
from functools import lru_cache
from audit_packed_merge import Audit as Previous
from audit_horner_division import Division,BitSyntax
import sys


class Audit(Previous):
    remaining=10

    def __init__(self):
        super().__init__()
        self.poly=Division(self,BitSyntax(self),self.cols,self.column_width(),self.big.L,self.codes,self.p)

    def numerical(self):
        v=self.column_width()
        second=self.eq(self.add(self.windows.layout.r,self.fields[0]),v)
        facts=[self.sizing.place(v,self.p),second]
        return [*super().numerical(),*(self.change(f,self.choices) for f in facts)]

    def residual(self,row):
        rest=super().residual(row)
        assert rest[:2]==[self.prod.defined(),self.prod.cancel()]
        assert rest[4:6]==self.division()
        F=self.poly.ops
        return [F.axioms(),F.xor(self.column_width()),*rest[2:4],*rest[6:]]

    def transform(self,part):
        src=super().transform(part)
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R':
                loc,z=args
                node=self.nodes[loc]
                if node[:2]==('+',self.degree):return self.poly.degree(z,node[2])
                if node[:2]==('+',self.zeros):return self.poly.vanishes(node[2],z)
                if node[:2]==('+',self.fields[2]):
                    _,product,u=self.nodes[node[2]]
                    a=self.nodes[product][1]
                    assert k==self.prod.raw(a,u,z)
                    return self.poly.ops.raw(a,u,z)
            return self.mk(op,*map(visit,args))
        out=visit(src)
        assert not self.free[abs(out)] & {6700,6701,8122}
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
