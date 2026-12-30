"""Recognize the two projections, the entire preserved prefix and minimality."""
from audit_edit_unique import Raw,Syntax
from audit_edit_places import Audit as Previous
import sys


def compatible(t,j,v):
    a=t.a
    c,h,x,k,y=a.variables(8138,5)
    past=a.imp(t.slot(c,k,y),t.project(k,j,v,y))
    earlier=a.every(k,h,a.imp(t.dy(k),a.every(y,t.N,past)))
    now=a.both(t.project(h,j,v,x),earlier)
    holds=a.imp(t.picked(c,h,x),now)
    for z,b in [(x,t.N),(h,t.top),(c,t.N)]:holds=a.every(z,b,holds)
    return a.both(a.lt(a.zero,v),holds)


def candidate(t,j,v):
    a=t.a
    u,=a.variables(8153,1)
    return a.both(compatible(t,j,v),-a.some(u,v,compatible(t,j,u)))


class Audit(Previous):
    def side(self,long):
        a=self.a
        N,L,b,U,cols,m,d,j=a.variables(8155,8)
        width=a.double(a.double(a.double(a.one))) if long else b
        t=Raw(a,N,L)
        def project(h,j,v,x):
            i,p=a.variables(2941,2)
            loc=a.add(a.mul(cols,i),j) if long else i
            bit=self.bit(U,v,a.add(a.mul(width,p),i))
            read=a.some(p,a.inc(h),a.both(self.place(p,h),bit))
            match=self.iff(self.bit(N,x,loc),read)
            if long:match=a.imp(a.lt(loc,b),match)
            return a.every(i,b,match)
        t.project=project
        args=[N,L,b,U,m,d]
        facts=[self.place(m,L),a.lt(a.zero,width),self.place(d,U),a.lt(a.mul(width,a.inc(m)),d)]
        if long:
            args.extend([cols,j])
            facts.extend([a.lt(a.zero,cols),a.eq(b,a.mul(cols,width))])
        c,h,x=a.variables(6582,3)
        edit=a.some(c,N,a.some(h,t.top,a.some(x,N,t.picked(c,h,x))))
        v=self.V(8154)
        return a.close(args,[*facts,edit],a.some(v,U,candidate(t,j,v)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    t=Audit(a)
    assert a.read(sys.argv[1])==a.both(t.side(True),t.side(False))
    print('Least positive candidates preserve every defined earlier slot and the requested replacement.')
