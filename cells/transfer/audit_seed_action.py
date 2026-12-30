"""Independently reconstruct the seed grid, both tests and the permutation."""
from audit_xor_shift import Binary
from audit_ledger import SliceSpec, Syntax
import sys


class Seed(SliceSpec):
    def iff(self,f,g):
        a=self.a
        return a.both(a.imp(f,g),a.imp(g,f))

    def bit(self,N,c,t):
        a=self.a
        p,q=a.variables(7027,1)[0],self.V(7026)
        position=a.change(self.hypotheses[0],{self.X:p,self.H:t})
        odd=a.inc(a.mul(self.two,q))
        slot=a.both(a.le(a.mul(p,odd),c),a.lt(c,a.mul(p,a.inc(odd))))
        return a.some(p,N,a.both(position,a.some(q,a.inc(c),slot)))

    def evaluate(self,B,t):
        a=self.a
        return a.add(B[0],a.mul(t,a.add(B[1],a.mul(t,B[2]))))

    def grid_bit(self,x,t,v):
        a=self.a
        mask=a.both(a.eq(self.evaluate(self.row,t),v),self.bit(self.domain,x,t))
        return self.iff(mask,-a.rel(a.add(self.seed,t),v))

    def grid_test(self,f,x,swap):
        a=self.a
        t,u=a.variables(1915,2)
        B=a.variables(1970,3)
        z=self.V(7104)
        same=self.iff(self.bit(self.domain,u,t),self.grid_bit(x,t,self.evaluate(B,t)))
        value=a.some(u,self.domain,a.both(a.every(t,self.width,same),a.rel(self.rule,u)))
        piece=a.both(a.eq(t,self.evaluate(B,self.radix)),value)
        for q in reversed(B):piece=a.some(q,self.radix,piece)
        if swap:
            here=a.eq(self.evaluate(self.row,self.radix),t)
            piece=a.both(a.imp(here,-piece),a.imp(-here,piece))
        word=a.every(t,self.H,self.iff(self.bit(self.X,z,t),piece))
        return self.hit(f,word)

    def permutation(self):
        a,b,U=self.a,Binary(self.a),self.domain
        m,x,z,v=a.variables(7332,4)
        unique=a.every(v,U,a.imp(b.xor(U,m,x,v),a.eq(z,v)))
        row=a.some(z,U,a.conj(b.xor(U,m,x,z),b.xor(U,m,z,x),unique))
        return a.all(m,a.every(x,U,row))

    def agreement(self):
        a,b,U=self.a,Binary(self.a),self.domain
        m,x,z,f=a.variables(7328,4)
        def pair(swap):
            return self.iff(self.grid_test(f,x,swap),self.special(self.direct(f,z,swap)))
        rule=a.imp(b.xor(U,m,x,z),a.all(f,a.both(pair(False),pair(True))))
        return a.some(m,U,a.every(x,U,a.every(z,U,rule)))

    def statement(self):
        a=self.a
        args=[self.X,self.H,self.width,self.radix,*self.row,self.seed,self.rule,self.testbase]
        return a.close(args,[self.hypotheses[1]],a.both(self.permutation(),self.agreement()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Seed(a).statement(),'wrong seed action'
    print('Total involution and the same mask for all tests and both orientations confirmed.')
