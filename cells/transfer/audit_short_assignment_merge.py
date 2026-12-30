"""The history is local. Only the two exact field conditions remain."""
from audit_word_merge import Audit as Previous
from audit_tuned_merge import Audit as Tuned
from audit_packing import Statement
import sys


class Audit(Previous):
    remaining=2

    def numerical(self):
        width=self.mul(self.little.b,self.inc(self.slot_bits))
        room=self.lt(self.mul(width,self.steps),self.big.L)
        return [*super().numerical(),self.change(room,self.choices)]

    def transform(self,part):
        ops=self.poly.ops
        return self.close([],[ops.axioms(),ops.xor(self.column_width())],self.wphp)

    def verify(self,path):
        Tuned.verify(self,path)
        body=self.body(Statement.read(self,path))
        for _ in self.chosen:
            assert body>0 and self.nodes[body][0]=='E'
            body=self.nodes[body][2]
        for _ in self.footprint():body=self.pair(body)[1]
        for _ in range(3):body=self.after(body)
        _,numbers,part=self.unpair(body,3)
        assert numbers==self.conj(*self.numerical())
        while part<0 and self.nodes[-part][0]=='E':part=self.body(part)
        for _ in range(self.remaining):part=self.tail(part)
        assert part==self.wphp
        print(f'There are {self.remaining} field conditions before the exact free-relation collision matrix.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
