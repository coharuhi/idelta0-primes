"""Audit the common seed array and the change of just one output bit."""
from audit_sample_steps import Steps, Syntax
import sys


class Embedded(Steps):
    def grid_bit(self,x,t,v):
        a=self.a
        pos=a.add(a.mul(self.size,t),v)
        mask=a.both(a.eq(self.evaluate(self.row,t),v),self.bit(self.domain,x,t))
        return self.toggle(mask,self.beta(pos,self.seed))

    def embed(self):
        a=self.a
        x,y,f=a.variables(7406,3)
        ordinary=self.test(self.steps,f,y,self.seed,'plain')
        shifted=self.grid_test(f,x,False)
        all_tests=a.every(self.seed,self.P,a.every(f,self.tests,self.iff(ordinary,shifted)))
        return a.all(x,a.some(y,self.Y,all_tests))

    def matches(self,i,f,g):
        a=self.a
        z,y=a.variables(7409,2)
        j=self.V(1915)
        bit=self.bit(self.X,z,j)
        flip=a.eq(i,j)
        out=a.both(a.imp(flip,-bit),a.imp(-flip,bit))
        word=a.every(j,self.H,self.iff(self.bit(self.X,y,j),out))
        hit=a.rel(a.add(self.testbase,f),z)
        goal=a.rel(a.add(self.testbase,g),y)
        return a.every(z,self.X,a.every(y,self.X,a.close([],[word,hit],goal)))

    def flip_back(self):
        a=self.a
        f,g,x=a.variables(7413,3)
        flip=self.matches(self.evaluate(self.row,self.radix),f,g)
        return a.close([f,g,self.seed,x],[flip,self.grid_test(f,x,True)],self.grid_test(g,x,False))

    def statement(self):
        a=self.a
        args=[self.H,self.X,self.width,self.radix,*self.row,self.rule,self.testbase,
              self.Y,self.short,self.steps]
        guards=[self.hypotheses[0],a.lt(a.zero,self.width),a.lt(a.zero,self.radix),self.top,self.shape,
                *[a.lt(q,self.radix) for q in self.row]]
        return a.close(args,guards,a.both(self.embed(),self.flip_back()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Embedded(a).statement(),'wrong relation of the two seed arrays'
    print('Common short shift and one-bit test change confirmed.')
