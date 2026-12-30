"""Check that minimality is with respect to the coefficient bits alone."""
from audit_edit_realize import Raw,Syntax,Previous,candidate
import sys


def canonical(a,bits,U,m,v,x):
    t,i,z=a.variables(3015,3)
    addr=a.add(a.mul(v,t),i)
    hit=bits.iff(bits.bit(U,x,addr),bits.bit(U,z,addr))
    agree=a.every(t,a.inc(m),a.every(i,v,hit))
    return a.both(a.lt(a.zero,x),-a.some(z,x,a.both(a.lt(a.zero,z),agree)))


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
        args=[N,L,b,U,m]
        facts=[self.place(m,L)]
        if long:
            args.extend([cols,j])
            facts.extend([a.lt(a.zero,cols),a.eq(b,a.mul(cols,width))])
        v=self.V(3026)
        facts.append(candidate(t,j if long else None,v))
        return a.close([*args,v],facts,canonical(a,self,U,m,width,v))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    t=Audit(a)
    assert a.read(sys.argv[1])==a.both(t.side(True),t.side(False))
    print('Both readers choose least positive representatives of the coefficient bits.')
