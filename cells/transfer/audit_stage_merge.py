"""Recognize stage-specific short targets and check that edit agreement
is absent from the short score hypotheses."""
from functools import lru_cache
from audit_column_merge import Audit as Previous
from audit_edit_address import Address
from audit_edit_realize import candidate
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.choices[self.stride]=self.inc(self.sq(self.sq(self.choices[self.codes])))
        self.zones=Address(self,self.base,self.stride,self.codes,self.steps)

    def numerical(self):
        return [*super().numerical(),self.lt(self.zero,self.choices[self.stride])]

    def retained(self,inputs):
        public,banks,scores=super().retained(inputs)
        assert scores==self.short_scores()
        return [public,banks,self.short_scores(include_edit=False)]

    def obligations(self,o):
        u,t,s,z,v=self.variables(6413,5)
        cmp=self.every(t,self.n,self.imp(self.cell(o,t,self.zero),self.cell(o,t,u)))
        hs=[self.lt(self.zero,v),self.value(o,v,s,z),-self.eq(v,u)]
        same=self.every(v,self.codes,self.close([],hs,self.root(o,v,s)))
        values=self.every(s,self.p,self.some(z,self.p,self.both(self.value(o,u,s,z),same)))
        rule=self.close([],[self.lt(self.zero,u),self.target(o,u)],self.both(cmp,values))
        return self.every(u,self.codes,rule)

    def residual(self,row):
        rest=super().residual(row)
        assert rest[6]==self.value_links()[0]
        i,g=self.variables(6418,2)
        both=self.both(*(self.obligations(self.short_offset(i,g,b)) for b in (False,True)))
        rest[6]=self.every(i,self.steps,self.every(g,self.codes,self.imp(self.seen(self.inc(i),g),both)))
        return rest

    def transform(self,part):
        src=super().transform(part)
        little=self.actual(self.little)
        i=little.i=self.variables(8177,1)[0]
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][:2]==('+',self.valbase):
                o=self.nodes[self.nodes[args[0]][2]][1]
                assert k==self.target(o,args[1])
                required=candidate(little,None,args[1])
                first=self.every(i,self.steps,self.imp(self.zones.inside(o,i),required))
                last=self.imp(self.le(self.zones.start(self.steps),o),k)
                return self.both(first,last)
            return self.mk(op,*map(visit,args))
        return visit(src)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
