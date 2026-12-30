"""Reconstruct the scheduled reading and its interval theorem."""
from audit_shear import Audit as Previous
from audit_fibers import Fibers
from audit_survivors import Kept,Binary
import sys


class Schedule(Kept):
    def __init__(self,a,bits,N,Q,J,base,palette,f,pitch):
        super().__init__(a,Q,base)
        self.bits,self.N,self.J=bits,N,J
        self.palette,self.f,self.pitch=palette,f,pitch
        self.S=a.mul(a.sq(f.p),f.q)

    def scale(self,j,t):
        return self.bits.place(self.a.mul(j,self.f.r),t)

    def word(self,j,y,s):
        a,b=self.a,self.bits
        v,=a.variables(2709,1)
        at=a.add(a.mul(j,self.pitch),v)
        return a.every(v,self.pitch,b.iff(b.bit(self.S,s,v),b.bit(b.X,y,at)))

    def kept(self,y,h,limit):
        a=self.a
        s,j,t=a.variables(2710,3)
        read=Fibers(a,self.N,t,self.palette,self.f).reading(h,s)
        yes=a.some(s,self.S,a.both(self.word(j,y,s),read))
        return a.every(j,self.J,a.every(t,limit,a.imp(self.scale(j,t),yes)))

    def statement(self):
        a=self.a
        j,L,y,h,k,c=a.variables(2743,6)
        hs=[Binary(a).dy(L),self.kept(y,h,L),self.kept(y,k,L),self.inside(h,L,c),self.inside(k,L,c)]
        rule=a.close([y,h,k,c],hs,a.eq(h,k))
        return a.close([j,L],[a.le(j,self.J),self.scale(j,L)],rule)


class Audit(Previous):
    def __init__(self):
        super().__init__()
        N,J,_,_,_,_,_,_=self.args
        Q,D=self.variables(2672,2)
        self.select=Schedule(self,self.bits,N,Q,J,None,self.palette,self.prod,D)

    def parameters(self):
        N,J,r,q,k,B,field,addr=self.args
        return [N,J,r,q,field,addr,self.select.Q,self.select.pitch]

    def inputs(self):
        f=self.select
        return [self.bits.place(f.f.r,f.f.q),self.bits.place(f.pitch,f.S),f.scale(f.J,f.Q),
                self.lt(self.one,f.Q)]

    def claim(self,part):
        assert part==self.select.statement()
        print('At most one hole per interval satisfies all earlier readings of the word.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
