"""Audit the nonzero cover and its common degree bound."""
from audit_horner_difference import *


class Covers(Differences):
    def equivalent(self,src,dst):
        a=self.a
        j,i=a.variables(3118,2)
        return a.every(j,self.c,a.every(i,self.v,self.bits.iff(src(j,i),dst(j,i))))

    def tail(self,src,dst,d):
        a=self.a
        j,i=a.variables(3118,2)
        agree=a.every(i,self.v,self.bits.iff(src(j,i),dst(j,i)))
        return a.every(j,self.c,a.imp(a.lt(d,j),agree))

    def cover(self,src,dst,d):
        a=self.a
        x,y,f=a.variables(3120,3)
        same=a.close([],[self.evaluate(src,x,y),self.evaluate(dst,x,y)],self.vanishes(f,x))
        cases=a.every(x,self.p,a.every(y,self.p,same))
        goal=a.some(f,self.U,a.both(self.degree(f,d),cases))
        return a.close([],[-self.equivalent(src,dst),self.tail(src,dst,d)],goal)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Covers(a,BitSyntax(a),*args)
    f,x,y,d=a.variables(3123,4)
    hs=[*vec.inputs(),vec.ops.axioms(),vec.ops.xor(vec.v)]
    basic=a.imp(a.lt(a.zero,vec.c),a.some(f,vec.U,vec.degree(f,d)))
    cover=vec.cover(vec.entry(x),vec.entry(y),d)
    goal=a.both(basic,a.all(x,a.all(y,cover)))
    assert a.read(sys.argv[1])==a.close([*args,d],hs,goal)
    print('The nonzero polynomial covers all agreements and satisfies the tail bound.')
