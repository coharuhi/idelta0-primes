"""Remove column existence and long edit compatibility from the matrix."""
from copy import copy
from functools import lru_cache
from audit_output_merge import Audit as Previous
from audit_edit_realize import candidate
import sys


class Audit(Previous):
    remaining=13

    def numerical(self):
        h=self.mul(self.sizing.num(6),self.e)
        n=self.inc(self.inc(self.inc(self.inc(h))))
        d=self.big.L
        eight=self.sizing.num(8)
        b=self.little.b
        facts=[self.sizing.place(n,d),self.lt(self.zero,eight),self.sizing.place(d,self.codes),
               self.lt(self.mul(eight,self.inc(n)),d),self.sizing.place(h,self.little.L),
               self.lt(self.zero,b),self.lt(self.mul(b,self.inc(h)),d),self.eq(self.big.b,self.mul(self.cols,eight))]
        return [*super().numerical(),*(self.change(f,self.choices) for f in facts)]

    def retained(self,inputs):
        aligned,*rest=super().retained(inputs)
        assert aligned==self.big.aligned(None)
        return rest

    def residual(self,row):
        rest=super().residual(row)
        assert rest[8]==self.constraints()[0]
        return rest[:8]+rest[9:]

    def actual(self,t):
        out=copy(t)
        out.project=lambda h,j,v,x:self.project(t,h,j,v,x)
        return out

    def transform(self,part):
        src=super().transform(part)
        reader=self.actual(self.big)
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][:2]==('+',self.intended):
                j=self.nodes[args[0]][2]
                return candidate(reader,j,args[1])
            return self.mk(op,*map(visit,args))
        result=visit(src)
        assert 6481 not in self.free[abs(result)]
        return result


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
