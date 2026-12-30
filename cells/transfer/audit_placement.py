"""Reconstruct the numerical order, placement and XOR shift of a mask."""
from audit_windows import Windows, Syntax
from audit_layout import Layout
from audit_xor_shift import Binary
import sys


class Ordered(Windows):
    def __init__(self,a,post):
        super().__init__(a)
        self.layout=Layout(a)
        self.post=post
        self.w=self.layout.w

    def mask_bit(self,r,t):
        a,b=self.a,self.V(7474)
        match=self.layout.position(self.post,t,b)
        return a.some(b,self.w,a.both(match,self.bit(self.n,r,b)))

    def placed(self,j,r,x,y):
        a=self.a
        c,d=a.variables(7432,2)
        mask=a.some(c,self.w,a.both(a.eq(self.at(j,c),d),self.mask_bit(r,c)))
        digit=self.toggle(mask,self.bit(self.X,x,d))
        return a.every(d,self.H,self.iff(self.bit(self.X,y,d),digit))

    def ordered(self,j,b,x,y):
        a=self.a
        c,t,d=a.variables(7480,3)
        inside=self.iff(self.bit(self.X,y,self.at(j,t)),self.mask_bit(b,t))
        away=-a.some(c,self.w,a.eq(self.at(j,c),d))
        same=self.iff(self.bit(self.X,y,d),self.bit(self.X,x,d))
        return a.both(a.every(t,self.w,inside),a.every(d,self.H,a.imp(away,same)))

    def mapping(self):
        a=self.a
        j,x,m,r,b,y=a.variables(7492,6)
        pair=(b,r) if self.post else (r,b)
        match=Binary(a).xor(self.n,m,*pair)
        effect=a.imp(self.placed(j,r,x,y),self.ordered(j,b,x,y))
        law=a.imp(match,a.every(y,self.X,effect))
        shift=a.some(m,self.n,a.every(r,self.n,a.every(b,self.n,law)))
        return a.close([j,x],[a.le(self.at(j,self.w),self.H)],shift)

    def exists(self):
        a=self.a
        j,b,x,y=a.variables(7484,4)
        return a.close([j,b,x],[],a.some(y,self.X,self.placed(j,b,x,y)))

    def top_mask(self):
        return self.a.change(self.hypotheses[0],{self.X:self.n,self.H:self.w})

    def statement(self):
        a=self.a
        assert not self.post
        other=Ordered(a,True)
        args=[self.H,self.X,self.n,self.layout.r,self.pitch,self.w]
        inputs=[self.hypotheses[0],self.top_mask(),*self.layout.shape()]
        return a.close(args,inputs,a.conj(self.mapping(),other.mapping(),other.exists()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Ordered(a,False).statement(),'wrong order or quantification of masks'
    print('One translation before every mask, in both directions, and total post placement confirmed.')
