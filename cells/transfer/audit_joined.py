"""Audit one common seed list, fixed long grid rows and single-bit changes."""
from audit_lists import Audit as Previous
from audit_row_shift import Embedded
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.shared=Embedded(self)
        self.grid0=self.shared.V(7420)

    def inputs(self):
        t=self.shared
        extent=self.add(self.grid0,self.double(self.mul(t.tests,t.H)))
        return [*super().inputs(),self.le(self.mul(self.P,extent),self.codes)]

    def parameters(self):
        values=super().parameters()
        values.remove(self.shared.V(6811))
        return [*values,self.grid0]

    def grid_table(self):
        t=self.shared
        a=t.evaluate(t.row,t.radix)
        c=self.add(self.grid0,self.double(t.code(a,t.f)))
        k=self.address(c,t.seed)
        x=t.V(7427)
        def entry(second):
            row=self.add(k,self.P) if second else k
            return t.iff(self.rel(row,x),t.grid_test(t.f,x,second))
        body=self.imp(t.in_range,self.both(entry(False),entry(True)))
        args=[*[(q,t.radix) for q in t.row],(t.f,t.tests),(t.seed,self.P),(x,self.limit)]
        for q,bound in reversed(args):body=self.every(q,bound,body)
        return body

    def change_at(self,l,r,a):
        t=self.shared
        f,g=t.f,t.V(7426)
        j,u=self.variables(7428,2)
        def sample(k):return t.test(t.steps,k,self.zero,u,'plain')
        first=self.imp(self.rel(self.address(l,u),a),sample(f))
        last=self.imp(sample(g),self.rel(self.address(r,u),a))
        probes=self.every(u,self.P,self.both(first,last))
        body=self.both(t.matches(j,f,g),probes)
        return self.some(j,t.H,self.some(f,t.tests,self.some(g,t.tests,body)))

    def changes(self,post):
        j,t,a=self.variables(6057,3)
        l,r=self.slot(j,t,post),self.slot(j,self.inc(t),post)
        if post:l,r=r,l
        tests=self.every(a,self.L,self.change_at(l,r,a))
        return self.every(j,self.J if post else self.inc(self.J),self.every(t,self.w,tests))

    def premises(self,row):return self.hypotheses(row)

    def word_inputs(self,score):
        sep,aligned,small,public,banks,_,tables,short=super().word_inputs(score)
        return [sep,aligned,small,public,banks,tables,short,
                self.grid_table(),self.changes(False),self.changes(True)]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
