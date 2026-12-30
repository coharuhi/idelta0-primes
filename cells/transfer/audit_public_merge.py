"""Remove the menu hypotheses and expand the actual query at every use."""
from functools import lru_cache
from audit_tuned_merge import Audit as Previous
from audit_test_keys import Keys
import sys


class Audit(Previous):
    def direct(self,f,z):
        j,t,b=self.variables(2908,3)
        keys=Keys(self,self.L,self.w)
        def side(post):
            w=self.window(post)
            key=keys.index(j,t,b,post)
            ask=w.test_mask(j,self.inc(j) if post else j,t,b,z)
            body=self.both(self.eq(f,key),ask)
            row=self.some(t,self.inc(self.w),self.some(b,self.L,body))
            return self.some(j,self.J if post else self.inc(self.J),row)
        return self.either(side(False),side(True))

    def local_table(self,post):
        j,t,b,z,u=self.variables(7452,5)
        w=self.window(post)
        slot=self.slot(j,t,post)
        f=self.add(self.mul(self.L,slot),b)
        sampled=w.test(w.steps,f,self.zero,u,'plain')
        link=w.iff(self.rel(self.address(slot,u),b),sampled)
        row=self.every(b,self.L,self.every(u,self.P,link))
        return self.every(j,self.J if post else self.inc(self.J),self.every(t,self.inc(self.w),row))

    def transform(self,part):
        row,score,_,rest=self.public(part)
        tests=self.word_inputs(score)
        assert tests[-4:-2]==[self.description(p) for p in (False,True)]
        goal=self.close([],[*self.needs(row),*tests[:-4],self.local_table(False),self.local_table(True)],self.wphp)
        key=self.windows.testbase
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            if k==rest:return visit(goal)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.nodes[args[0]][:2]==('+',key):
                return self.direct(self.nodes[args[0]][2],args[1])
            return self.mk(op,*map(visit,args))
        out=visit(part)
        assert 7102 not in self.free[abs(out)]
        return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
