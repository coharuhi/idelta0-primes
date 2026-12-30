"""Recognize both address decoders throughout the collision statement."""
from copy import copy
from audit_sampled_merge import Audit as Previous
import sys


class Audit(Previous):
    def numerical(self):
        t=self.stages
        n=self.mul(t.tests,self.mul(t.Y,self.mul(t.Y,self.inc(t.steps))))
        size=self.add(self.origin,self.mul(self.pack4,n))
        zones=[self.le(self.limit,self.origin),self.le(size,self.grid0)]
        return [*super().numerical(),*(self.change(f,self.choices) for f in zones)]

    def retained(self,inputs):
        assert len(inputs)==12 and inputs[5]==self.short_tables() and inputs[7]==self.grid_table()
        return [*inputs[:5],inputs[6]]

    def short_rows(self,k,u):
        t=self.stages
        i,y,z,f=self.variables(2921,4)
        g=self.base_of(i,y,z,f)
        def entry(off,shift,extra):
            row=self.add(off,self.double(self.one)) if extra else off
            return self.both(self.eq(k,row),t.test(i,f,shift,u,'last' if extra else 'plain'))
        fields=self.either(entry(g,y,False),self.either(entry(self.inc(g),z,False),
               self.either(entry(g,y,True),entry(self.inc(g),z,True))))
        return self.some(i,self.inc(t.steps),self.some(y,t.Y,self.some(z,t.Y,self.some(f,t.tests,fields))))

    def long_rows(self,k,x):
        t=copy(self.shared)
        t.row=self.variables(2925,3)
        f,t.seed=self.variables(2928,2)
        c=self.add(self.grid0,self.double(t.code(t.evaluate(t.row,t.radix),f)))
        loc=self.address(c,t.seed)
        first=self.both(self.eq(k,loc),t.grid_test(f,x,False))
        last=self.both(self.eq(k,self.add(loc,self.P)),t.grid_test(f,x,True))
        body=self.some(f,t.tests,self.some(t.seed,self.P,self.either(first,last)))
        for v in reversed(t.row):body=self.some(v,t.radix,body)
        return body

    def upper(self,k,x):
        before=self.both(self.lt(k,self.grid0),self.short_rows(k,x))
        after=self.both(self.le(self.grid0,k),self.long_rows(k,x))
        return self.both(self.le(self.limit,k),self.either(before,after))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
