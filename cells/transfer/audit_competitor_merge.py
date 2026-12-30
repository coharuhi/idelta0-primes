"""Reconstruct the two independent score counters and all actual competitors."""
from functools import lru_cache
from audit_palette_merge import Audit as Previous
from audit_competitors import Competitors,BitSyntax
import sys


class Audit(Previous):
    remaining=6

    def __init__(self):
        super().__init__()
        self.poly=Competitors(self,BitSyntax(self),self.cols,self.column_width(),self.big.L,self.codes,self.p)
        self.placeholder,self.candidate=self.variables(3194,2)

    def short_points(self):
        t=self.stages
        i,h,u=self.variables(7389,3)
        def side(post):
            o=self.short_offset(i,h,post)
            def valid(second):
                j=self.add(self.P,u) if second else u
                return self.imp(t.answer(i,h,u,post,second),self.cell(o,j,self.zero))
            return self.every(u,self.P,self.both(valid(False),valid(True)))
        return self.every(i,t.steps,self.every(h,t.limit,self.both(side(False),side(True))))

    def extra_templates(self):return []

    def retained(self,inputs):
        public,banks,scores=super().retained(inputs)
        assert banks==self.banks() and scores==self.short_scores(include_edit=False)
        # Pass one open request through all prior expansions, then use it
        # only to rebuild the competitor relation at an arbitrary offset.
        return [public,self.short_points(),*self.extra_templates(),self.target(self.placeholder,self.candidate)]

    def transform(self,part):
        src=super().transform(part)
        *blocks,rest=self.unpair(src,8)
        hs=[]
        for _ in range(6):
            hs.append(-self.nodes[rest][1])
            rest=self.tail(rest)
        self.expanded=[]
        for _ in self.extra_templates():
            self.expanded.append(-self.nodes[rest][1])
            rest=self.tail(rest)
        assert self.tail(rest)==self.wphp
        template=-self.nodes[rest][1]
        src=self.conj(*blocks,self.close([],hs,self.wphp))
        p=self.poly
        origin,=self.variables(6100,1)
        def offset(o):
            return o==origin or self.nodes[o][:2]==('+',self.base)
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][0]=='+':
                loc,v=args
                _,o,t=self.nodes[loc]
                if offset(o) and v!=self.zero:
                    assert k==self.cell(o,t,v)
                    return p.bits.iff(self.cell(o,t,self.one),p.prediction(v,t))
                if self.nodes[o][0]=='+' and self.nodes[o][2]==self.n and offset(self.nodes[o][1]):
                    row=self.nodes[o][1]
                    assert k==self.root(row,v,t)
                    def request(u):return self.change(visit(template),{self.placeholder:row,self.candidate:u})
                    return p.root(request,v,t)
                if self.nodes[o][0]=='+' and self.nodes[self.nodes[o][1]][:2]==('+',self.valbase):
                    row=self.nodes[self.nodes[self.nodes[o][1]][2]][1]
                    _,prod,z=self.nodes[v]
                    code=self.nodes[prod][2]
                    assert k==self.value(row,code,t,z)
                    return p.trial_value(code,t,z)
            return self.mk(op,*map(visit,args))
        self.template=visit(template)
        result=visit(src)
        assert not self.free[abs(result)] & {3194,3195,6400}
        return result


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
