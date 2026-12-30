"""One source row and a numerical upper interval, with no target row."""
from audit_xor_shift import Binary, Statement
import sys


class Audit(Statement):
    def parameters(self):return []
    def inputs(self):return []

    def claim(self,part):
        b=Binary(self)
        laws,rest=self.pair(part)
        k,n=self.variables(7237,2)
        m,src,c=self.variables(7221,3)
        x,y=self.variables(7226,2)
        u=self.variables(7528,1)[0]
        counts=self.counter('shifted row',laws,[k],self.limit,self.one,
                            lambda x,t:self.bit(self.rel(k,x),t))
        clause=self.close([],[b.xor(n,m,x,y),self.rel(src,x)],self.le(c,y))
        all_hits=self.every(x,n,self.every(y,n,clause))
        result=self.every(u,self.B,self.imp(counts(n,u,src),self.le(self.add(u,c),n)))
        requires=[self.le(n,self.limit),b.dy(n),self.le(c,n),all_hits]
        assert rest==self.close([n,m,src,c],requires,result),'wrong final interval'


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
