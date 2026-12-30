"""Recognize the two nested bounded unions and the polynomial exceptions."""
from audit_roots import Statement,Factors
import sys


class Audit(Factors,Statement):
    def __init__(self):
        super().__init__()
        self.codes,self.d,self.r,self.l,self.base=self.variables(7766,5)

    def inputs(self):return [self.le(self.l,self.H),self.le(self.d,self.H)]

    def parameters(self):return [self.codes,self.d,self.r,self.l,self.base,self.degree,self.zeros]

    def bad(self,i,j,s):return self.rel(self.add(self.base,self.add(self.mul(j,self.l),i)),s)

    def cover(self):
        f,s,i,j=self.variables(7758,4)
        law=self.every(s,self.p,self.imp(self.bad(i,j,s),self.vanishes(f,s)))
        cert=self.some(f,self.codes,self.both(self.at_degree(f,self.d),law))
        return self.every(j,self.l,self.every(i,j,cert))

    def found(self):
        s,=self.variables(7756,1)
        j,=self.variables(7771,1)
        i,=self.variables(7745,1)
        unsafe=self.some(j,self.l,self.some(i,j,self.bad(i,j,s)))
        return self.some(s,self.p,-unsafe)

    def claim(self,part):
        assert part==self.close([],[*self.division(),self.cover()],self.found())
        assert self.bounded[abs(part)]
        print('One point avoiding all pairs from root preservation and the degree bounds confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
