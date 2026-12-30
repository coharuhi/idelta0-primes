"""One field digit per column and an explicit choice of column count."""
from audit_stage_merge import Audit as Previous
from audit_output_merge import Audit as Outputs
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.chosen.append(self.cols)
        self.choices[self.cols]=self.cols
        self.slot_bits=self.variables(8163,1)[0]
        self.choices[self.slot_bits]=self.mul(self.sizing.num(6),self.e)

    def column_width(self):return self.double(self.double(self.slot_bits))

    def numerical(self):
        h=self.slot_bits
        n=self.inc(self.inc(self.inc(self.inc(h))))
        d=self.big.L
        v=self.column_width()
        b=self.little.b
        size=self.mul(self.cols,v)
        facts=[self.sizing.place(n,d),self.lt(self.zero,v),self.sizing.place(d,self.codes),
               self.lt(self.mul(v,self.inc(n)),d),self.sizing.place(h,self.little.L),
               self.lt(self.zero,b),self.lt(self.mul(b,self.inc(h)),d),self.le(self.big.b,size),
               self.lt(self.zero,self.stride),self.lt(size,d),self.le(self.mul(v,self.inc(self.r)),self.H)]
        return [*Outputs.numerical(self),*(self.change(f,self.choices) for f in facts)]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
