"""Reconstruct every palette occurrence in the counters and survivor tests."""
from functools import lru_cache
from audit_interpolation_merge import Audit as Previous
import sys


class Audit(Previous):
    remaining=7

    def numerical(self):
        facts=[self.le(self.cells.N,self.X),self.le(self.H,self.mul(self.column_width(),self.cols)),
               self.le(self.cols,self.d)]
        return [*super().numerical(),*(self.change(f,self.choices) for f in facts)]

    def residual(self,row):
        rest=super().residual(row)
        palette=self.cells.palette
        assert rest[2:4]==[palette.defined(),palette.separation()]
        return rest[:2]+rest[4:]

    def transform(self,part):
        src=super().transform(part)
        palette=self.cells.palette
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][:2]==('+',palette.base):
                loc,z=args
                _,prod,s=self.nodes[self.nodes[loc][2]]
                h=self.nodes[prod][1]
                assert k==palette.raw(s,h,z)
                def source(j,i):
                    return self.poly.bits.bit(self.X,h,self.add(self.mul(self.column_width(),j),i))
                return self.poly.evaluate(source,s,z)
            return self.mk(op,*map(visit,args))
        out=visit(src)
        assert 7666 not in self.free[abs(out)]
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
