"""Recognize the direct sample formula within every operational counter."""
from functools import lru_cache
from audit_public_merge import Audit as Previous
import sys


class Audit(Previous):
    def lower(self,k,x):
        l,u=self.variables(2914,2)
        f=self.add(self.mul(self.L,l),x)
        w=self.windows
        hit=w.test(w.steps,f,self.zero,u,'plain')
        body=self.both(self.eq(k,self.address(l,u)),hit)
        return self.some(l,self.p,self.some(u,self.P,body))

    def upper(self,k,x):return self.both(self.le(self.limit,k),self.rel(k,x))

    def probe(self,k,x):return self.either(self.lower(k,x),self.upper(k,x))

    def residual(self,row):return self.needs(row)

    def retained(self,inputs):return inputs[:-4]

    def transform(self,part):
        row,score,_,rest=self.public(part)
        index,colors,rows,mask,tests,scores,slices,old=self.unpair(part,8)
        assert old==rest
        inputs=self.word_inputs(score)
        assert inputs[-4:-2]==[self.description(p) for p in (False,True)]
        goal=self.close([],[*self.residual(row),*self.retained(inputs)],self.wphp)
        @lru_cache(None)
        def expand(k,all_rows):
            if k<0:return -expand(-k,all_rows)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and (all_rows or self.free[args[0]] & {7380,7420}):
                return self.probe(*args)
            return self.mk(op,*(expand(v,all_rows) for v in args))
        new=self.conj(index,colors,rows,expand(mask,True),expand(tests,True),scores,slices,expand(goal,False))
        key=self.windows.testbase
        @lru_cache(None)
        def direct(k):
            if k<0:return -direct(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][:2]==('+',key):
                return self.direct(self.nodes[args[0]][2],args[1])
            return self.mk(op,*map(direct,args))
        out=direct(new)
        assert 7102 not in self.free[abs(out)]
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
