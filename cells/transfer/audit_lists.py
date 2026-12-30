"""Reconstruct the numerical menus, seed lists, four table columns and scores."""
from copy import copy
from audit_seeded import Audit as Previous
from audit_sample_steps import Steps
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.stages=Steps(self)
        self.origin=self.stages.V(7380)
        self.pack4=self.double(self.double(self.one))

    def parameters(self):
        names=super().parameters()
        names.remove(self.mark)
        names.remove(self.stages.V(6810))
        return [*names,self.stages.Y,self.stages.short,self.origin]

    def inputs(self):
        t=self.stages
        n=self.mul(t.tests,self.mul(t.Y,self.mul(t.Y,self.inc(t.steps))))
        size=self.add(self.origin,self.mul(self.pack4,n))
        return [*super().inputs(),t.top,t.shape,self.le(size,self.codes),self.le(t.limit,self.codes),
                self.le(self.mul(self.P,self.double(t.limit)),self.little.N)]

    def base_of(self,i,y,z,f):
        t=self.stages
        shift=self.add(self.mul(t.Y,self.add(self.mul(t.Y,i),y)),z)
        return self.add(self.origin,self.mul(self.pack4,t.code(shift,f)))

    def seen(self,i,g):
        t=self.stages
        if self.mark!=t.V(6810):return self.lt(g,t.limit)
        y,z,f=self.variables(7381,3)
        ok=self.both(self.eq(self.base_of(i,y,z,f),g),t.tail(i,y,z))
        return self.some(y,t.Y,self.some(z,t.Y,self.some(f,t.tests,ok)))

    def short_tables(self):
        t=self.stages
        i,y,z,f,u=self.variables(7384,5)
        g=self.base_of(i,y,z,f)
        def entry(off,shift,extra):
            k=self.add(off,self.double(self.one)) if extra else off
            return t.iff(self.rel(k,u),t.test(i,f,shift,u,'last' if extra else 'plain'))
        fields=self.conj(entry(g,y,False),entry(self.inc(g),z,False),entry(g,y,True),entry(self.inc(g),z,True))
        return self.every(i,self.inc(t.steps),self.every(y,t.Y,self.every(z,t.Y,
                          self.every(f,t.tests,self.every(u,self.P,fields)))))

    def short_scores(self,include_edit=True):
        t=self.stages
        i,h,u=self.variables(7389,3)
        def side(post):
            o=self.short_offset(i,h,post)
            def valid(second):
                j=self.add(self.P,u) if second else u
                return self.imp(t.answer(i,h,u,post,second),self.rel(self.add(o,j),self.zero))
            score=self.every(u,self.P,self.both(valid(False),valid(True)))
            if not include_edit:return self.conj(*self.witnesses(o),score)
            return self.conj(*self.witnesses(o),score,self.change(self.little.aligned(o),{self.little.i:i}))
        return self.every(i,t.steps,self.every(h,t.limit,self.both(side(False),side(True))))

    def premises(self,row):
        table=copy(self)
        table.mark,table.long_mark=self.variables(6810,2)
        return [*table.hypotheses(row),*table.bridges()]

    def word_inputs(self,score):
        sep,aligned,small,_,*rest=super().word_inputs(score)
        return [sep,aligned,small,*rest,self.short_tables(),self.short_scores()]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
