"""One parent, its child width and its q children for every stage."""
from audit_window_blocks import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def result(self,j,x):
        a,q,Q=self.a,self.q,self.Q
        c,u,d,y,z,r,h,t,T,b=a.variables(8004,10)
        child=a.add(a.mul(b,q),c)
        pre=a.add(a.mul(a.add(a.mul(u,q),c),q),d)
        ask=a.close([u,d,y],[a.lt(d,q),self.ordered(j,pre,x,y)],self.block(j,y,child))
        low=a.every(c,q,a.conj(a.lt(child,Q),a.lt(a.mul(child,t),Q),ask))
        hs=[self.other.ordered(j,z,x,y),self.scale(a.inc(j),r),
            a.lt(a.mul(h,r),Q),self.block(a.inc(j),y,h)]
        rule=a.close([r],hs,a.both(a.eq(r,T),a.eq(h,b)))
        high=a.close([z,y],[],a.every(h,Q,rule))
        cells=a.conj(self.scale(j,t),self.scale(a.inc(j),T),a.eq(T,a.mul(q,t)),
                     a.lt(a.mul(b,T),Q),self.block(a.inc(j),x,b),low,high)
        return a.some(t,a.inc(Q),a.some(T,a.inc(Q),a.some(b,Q,cells)))

    def statement(self):
        a=self.a
        args=[self.H,self.X,self.n,self.q,self.J,self.Q,self.r,self.pitch,self.w]
        hs=[self.place(self.r,self.q),a.le(self.q,self.n),self.top_mask(),*self.layout.shape(),
            self.scale(self.J,self.Q),a.le(self.at(self.J,self.w),self.H)]
        j,x=a.variables(8014,2)
        return a.close(args,hs,a.every(j,self.J,a.all(x,self.result(j,x))))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('One parent works for all ordered words in the same window.')
