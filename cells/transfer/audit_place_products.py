"""Only supplied binary places and factors bounded by the top place."""
from audit_placement import Ordered,Syntax
import sys


class Audit(Ordered):
    def __init__(self,a):super().__init__(a,False)

    def place(self,i,u):
        return self.a.change(self.hypotheses[0],{self.H:i,self.X:u})

    def statement(self):
        a=self.a
        i,j,u=a.variables(7934,3)
        v,w=a.variables(7954,2)
        cond=[self.place(j,v),self.place(a.add(i,j),w)]
        mul=a.close([j,v,w],cond,a.eq(w,a.mul(u,v)))
        add=a.close([i,u],[self.place(i,u)],mul)
        j,m,t,T,U,J,Q,r,q=a.variables(7945,9)
        def scale(k,z):return self.place(a.mul(k,r),z)
        hs=[scale(J,Q),self.place(r,q)]
        data=a.conj(a.eq(a.add(a.inc(j),m),J),scale(j,t),scale(a.inc(j),T),
                    scale(m,U),a.eq(T,a.mul(q,t)),a.eq(Q,a.mul(T,U)))
        for x in (U,T,t):data=a.some(x,a.inc(Q),data)
        step=a.every(j,J,a.some(m,a.inc(J),data))
        return a.both(add,a.close([J,Q,r,q],hs,step))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Binary place products and all bounded stage factors confirmed.')
