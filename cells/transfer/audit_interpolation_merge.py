"""Check the rank condition is absent and every fit uses a Horner trace."""
from audit_algebra_merge import Audit as Previous
from audit_column_polynomial import Columns,BitSyntax
import sys


class Audit(Previous):
    remaining=9

    def __init__(self):
        super().__init__()
        self.poly=Columns(self,BitSyntax(self),self.cols,self.column_width(),self.big.L,self.codes,self.p)
        m=self.slot_bits
        for _ in range(4):m=self.inc(m)
        self.last_slot=m

    def numerical(self):
        facts=[self.le(self.inc(self.last_slot),self.cols),self.le(self.last_slot,self.r)]
        return [*super().numerical(),*(self.change(f,self.choices) for f in facts)]

    def residual(self,row):
        rest=super().residual(row)
        assert rest[-1]==self.constraints()[2]
        return rest[:-1]

    def evaluation_bit(self,a,y,i):
        return self.poly.bit(self.poly.column(self.last_slot,a),y,i)

    def transform(self,part):
        out=super().transform(part)
        assert 6482 not in self.free[abs(out)]
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
