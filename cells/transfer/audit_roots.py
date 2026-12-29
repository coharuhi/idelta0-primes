"""Verify the factorization conditions and the actual counted root sets."""
from audit_packing import Statement
import sys


class Factors:
    def __init__(self):
        super().__init__()
        self.degree,self.zeros=self.variables(6700,2)

    def at_degree(self,f,d):return self.rel(self.add(self.degree,d),f)
    def vanishes(self,f,y):return self.rel(self.add(self.zeros,f),y)

    def division(self):
        f,y,i,g,x=self.variables(6703,5)
        U,p=self.codes,self.p
        base=self.every(f,U,self.imp(self.at_degree(f,self.zero),self.every(y,p,-self.vanishes(f,y))))
        inherit=self.every(y,p,self.close([],[self.vanishes(f,y),-self.eq(y,x)],self.vanishes(g,y)))
        peel=self.some(g,U,self.both(self.at_degree(g,i),inherit))
        body=self.close([],[self.at_degree(f,self.inc(i)),self.vanishes(f,x)],peel)
        step=self.every(i,self.add(self.d,self.r),self.every(f,U,self.every(x,p,body)))
        return [base,step]


class Audit(Factors,Statement):
    def __init__(self):
        super().__init__()
        self.codes,self.d,self.r=self.variables(6722,3)

    def parameters(self):return [self.codes,self.d,self.r,self.degree,self.zeros]
    def inputs(self):return []

    def claim(self,part):
        first,rest=self.pair(part)
        h,=self.variables(6702,1)
        count=self.counter('polynomial roots',first,[h],self.p,self.one,lambda y,v:self.bit(self.vanishes(h,y),v))
        d,f,x,g,a=self.variables(6716,5)
        small=self.every(a,self.B,self.imp(count(self.p,a,f),self.le(a,d)))
        goal=self.every(f,self.codes,self.imp(self.at_degree(f,d),small))
        result=self.all(d,self.imp(self.le(d,self.add(self.d,self.r)),goal))
        assert rest==self.close([],self.division(),result)
        print('Root count from the degree-zero and division conditions confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
