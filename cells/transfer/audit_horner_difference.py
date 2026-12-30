"""Identify the coefficient difference and all its required roots."""
from audit_horner_division import *


class Differences(Division):
    def packed(self,src,f):
        a=self.a
        j,i=a.variables(3002,2)
        same=self.bits.iff(self.digit(f,j,i),src(j,i))
        return a.every(j,self.c,a.every(i,self.v,same))

    def difference(self,left,right):
        return lambda j,i:-self.bits.iff(left(j,i),right(j,i))

    def agreement(self):
        a=self.a
        u,v,x,y,f=a.variables(3113,5)
        left,right=self.entry(u),self.entry(v)
        stored=self.packed(self.difference(left,right),f)
        same=a.close([],[self.evaluate(left,x,y),self.evaluate(right,x,y)],self.vanishes(f,x))
        cases=a.every(x,self.p,a.every(y,self.p,same))
        return a.all(u,a.all(v,a.some(f,self.U,a.both(stored,cases))))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Differences(a,BitSyntax(a),*args)
    hs=[*vec.inputs(),vec.ops.axioms(),vec.ops.xor(vec.v)]
    assert a.read(sys.argv[1])==a.close(args,hs,vec.agreement())
    print('All common evaluations are roots of the XOR of the two coefficient vectors.')
