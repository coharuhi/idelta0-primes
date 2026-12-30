"""Reconstruct the auxiliary slice reader and substitute its predicted bit."""
from functools import lru_cache
from audit_query_merge import Audit as Previous
import sys


class Audit(Previous):
    remaining=3

    def extra_menus(self,signed):
        def clean(k,*args):
            if k!=2:return self.lt(self.zero,self.zero)
            return signed(k,*args)
        return [clean]

    def transform(self,part):
        src=super().transform(part)
        *blocks,rest=self.unpair(src,8)
        hs=[]
        for _ in range(4):
            hs.append(-self.nodes[rest][1])
            rest=self.tail(rest)
        assert rest==self.wphp
        src=self.conj(*blocks,self.close([],hs[:3],rest))
        y,t,u=self.variables(3230,3)
        a,b=self.variables(3219,2)
        clean=self.change(self.slice_template,{a:y,b:u})
        table=self.with_queries(clean,[None,self.expanded[2]])
        assert not self.free[abs(table)] & {7101,7351}
        signal=self.poly.prediction(u,t)
        def beta(x):
            hit=self.eq(x,self.add(self.mul(y,self.P),t))
            body=self.conj(hit,table,signal)
            return self.some(y,self.p,self.some(t,self.P,self.some(u,self.codes,body)))
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and args[0]==self.sample.rule:return beta(args[1])
            return self.mk(op,*map(visit,args))
        out=visit(src)
        assert 7101 not in self.free[abs(out)]
        self.stage_code=visit(self.with_queries(self.stage_template,self.expanded[:2]))
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
