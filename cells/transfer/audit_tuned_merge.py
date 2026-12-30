"""Specialize the audited scheduled theorem, retaining all nonnumeric data."""
from pathlib import Path
from audit_tuning import Audit as Previous
import sys


class Audit(Previous):
    def transform(self,part):return part

    def expected(self,previous):
        root=self.body(self.body(previous))
        for _ in range(3):root=self.tail(root)
        for _ in range(3):root=self.after(root)
        _,part=self.pair(root)
        rest=[]
        for x in self.parameters():
            assert self.var(part)==x
            part=self.body(part)
            if x not in self.choices:rest.append(x)
        for g in self.inputs():
            assert -self.nodes[part][1]==g
            part=self.tail(part)
        other=self.close(rest,[],self.change(self.transform(part),self.choices))
        core=self.conj(self.lt(self.one,self.B),self.conj(*self.numerical()),other)
        for x,n in [(self.m,self.inc(self.B)),(self.B,self.X),(self.h,self.H)]:
            core=self.some(x,n,core)
        return self.fold(self.ex,self.chosen,self.conj(*self.footprint(),core))

    def verify(self,path):
        origin=Path(__file__).resolve().parent/'scheduled_merge/statement.goal'
        self.check(origin)
        expected=self.expected(self.read(origin))
        self.goal_path=Path(path)
        assert self.read(path)==expected
        print(f'The constructed sizes and all {len(self.numerical())} facts occur positively. The residual implication has the audited collision matrix.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
