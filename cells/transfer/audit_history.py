"""Check the exact dependence premise, row layout and bounded history."""
from audit_edit_places import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        T,v,d,U=a.variables(3821,4)
        t,j=a.variables(3800,2)
        i,z,w,u=a.variables(3808,4)
        def select(z,i,u):return a.rel(a.add(a.mul(z,T),i),u)
        def cell(z,j):return self.bit(U,z,a.add(a.mul(v,j),t))
        row=a.every(t,v,self.iff(cell(z,j),cell(w,j)))
        prefix=a.every(j,i,row)
        total=a.every(i,T,a.every(z,U,a.some(u,U,select(z,i,u))))
        keep=a.every(u,U,a.imp(select(z,i,u),select(w,i,u)))
        stable=a.every(i,T,a.every(z,U,a.every(w,U,a.imp(prefix,keep))))
        i,u,z=a.variables(3812,3)
        seen=a.every(t,v,self.iff(cell(z,i),self.bit(U,u,t)))
        valid=a.every(i,T,a.some(u,U,a.both(select(z,i,u),seen)))
        args=[a.lt(a.zero,v),self.place(d,U),a.lt(a.mul(v,T),d),total,stable]
        return a.close([T,v,d,U],args,a.some(z,U,valid))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('All earlier rows, the complete choice relation and the resulting history confirmed.')
