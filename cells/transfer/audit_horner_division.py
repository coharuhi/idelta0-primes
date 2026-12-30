"""Audit precisely the two polynomial obligations used by the root count."""
from audit_degree_scan import *


class Division(Degrees):
    def division(self,limit):
        a=self.a
        f,y,d,g,x=a.variables(6703,5)
        preserved=a.close([],[self.vanishes(f,y),-a.eq(y,x)],self.vanishes(g,y))
        goal=a.some(g,self.U,a.both(self.degree(g,d),a.every(y,self.p,preserved)))
        law=a.close([],[self.degree(f,a.inc(d)),self.vanishes(f,x)],goal)
        return a.every(d,limit,a.every(f,self.U,a.every(x,self.p,law)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Division(a,BitSyntax(a),*args)
    limit,=a.variables(3100,1)
    result=a.both(vec.constant(),vec.division(limit))
    assert a.read(sys.argv[1])==a.close([*args,limit],[*vec.inputs(),vec.ops.axioms()],result)
    print('The lower-degree nonzero quotient retains every root distinct from the chosen one.')
