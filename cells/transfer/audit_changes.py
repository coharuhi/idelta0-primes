"""Recognize both orders of the window and both changes of survivors."""
from audit_schedule import Audit as Previous,Schedule
from audit_placement import Ordered
from audit_products import Products
from audit_fibers import Fibers
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        N,J,_,q,k,B,field,_=self.args
        r=self.bits.layout.r
        self.prod=Products(self,self.bits,self.p,q,r,B,k,field)
        self.select=Schedule(self,self.bits,N,self.select.Q,J,None,self.palette,self.prod,self.bits.pitch)
        self.other=Ordered(self,True)
        self.bits.n=self.other.n=self.mul(self.select.S,q)

    def parameters(self):
        params=super().parameters()
        params[2]=self.prod.r
        return [*params,self.bits.w]

    def inputs(self):
        top,_,last,above=super().inputs()
        w=self.bits
        room=self.le(w.at(self.select.J,w.w),w.H)
        return [top,last,above,w.top_mask(),*w.layout.shape(),room]

    def claim(self,part):
        f,w=self.select,self.bits
        j,t,x,y,z,h=self.variables(2761,6)
        hs=[self.lt(j,f.J),f.scale(j,t),w.ordered(j,z,x,y)]
        same=w.iff(f.kept(x,h,t),f.kept(y,h,t))
        before=self.close([j,t,x,y,z,h],hs,same)
        j,t,x,y,s,d,h=self.variables(2773,7)
        q=self.prod.q
        z=self.add(self.mul(s,q),d)
        read=Fibers(self,f.N,t,f.palette,f.f).reading(h,s)
        hs=[self.lt(j,f.J),f.scale(j,t),self.lt(s,f.S),self.lt(d,q),
            self.other.ordered(j,z,x,y),f.kept(x,h,t),read]
        after=self.close([j,t,x,y,s,d,h],hs,f.kept(y,h,self.mul(q,t)))
        assert part==self.both(before,after)
        print('Earlier readings persist and the new reading advances the survivor test.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
