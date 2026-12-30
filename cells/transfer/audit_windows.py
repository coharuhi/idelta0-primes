"""Audit the empty mask and the two cases for a one-position extension."""
from audit_row_shift import Embedded, Syntax
import sys


class Windows(Embedded):
    def __init__(self,a):
        super().__init__(a)
        self.n=self.V(7449)
        self.pitch,self.stages=a.variables(7430,2)

    def at(self,j,t):
        a=self.a
        return a.add(a.mul(j,self.pitch),t)

    def mask_bit(self,r,t):return self.bit(self.n,r,t)

    def stage(self,k,y):return self.a.rel(self.a.add(self.stages,k),y)

    def test_mask(self,j,k,t,r,z):
        a=self.a
        b,d,y=a.variables(7432,3)
        bit=a.some(b,t,a.both(a.eq(self.at(j,b),d),self.mask_bit(r,b)))
        xor=self.toggle(bit,self.bit(self.X,z,d))
        okay=a.every(d,self.H,self.iff(self.bit(self.X,y,d),xor))
        hit=self.stage(k,y)
        return a.some(y,self.X,a.both(okay,hit))

    def flip(self,i,z,v):
        a=self.a
        d=self.V(1915)
        bit=self.bit(self.X,z,d)
        here=a.eq(i,d)
        right=a.both(a.imp(here,-bit),a.imp(-here,bit))
        return a.every(d,self.H,self.iff(self.bit(self.X,v,d),right))

    def at_zero(self):
        a=self.a
        j,k,r,z=a.variables(7436,4)
        hit=a.rel(a.add(self.stages,k),z)
        same=self.iff(self.test_mask(j,k,a.zero,r,z),hit)
        return a.close([j,k,r,z],[a.lt(z,self.X)],same)

    def extend(self):
        a=self.a
        j,k,t,r,z,v=a.variables(7443,6)
        start=self.test_mask(j,k,t,r,z)
        def end(u):return self.test_mask(j,k,a.inc(t),r,u)
        bit=self.mask_bit(r,t)
        first=a.imp(-bit,self.iff(start,end(z)))
        changed=self.flip(self.at(j,t),z,v)
        second=a.imp(bit,a.all(v,a.imp(changed,self.iff(start,end(v)))))
        return a.close([j,k,t,r,z],[],a.both(first,second))

    def statement(self):
        a=self.a
        names=[self.H,self.X,self.n,self.pitch,self.stages]
        return a.close(names,[self.hypotheses[0]],a.both(self.at_zero(),self.extend()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Windows(a).statement(),'wrong mask prefix or flip'
    print('Empty prefix and both single-bit cases confirmed.')
