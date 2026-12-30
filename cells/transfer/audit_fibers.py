"""Audit the regular labels and the exceptional polynomial for a pair."""
from audit_shear import Shear,Audit as Previous
from audit_survivors import Kept,Binary
from audit_roots import Factors
import sys


class Fibers(Shear):
    def label(self,h,k,x,u,v):
        a=self.a
        b,c,e,f=a.variables(2629,4)
        out=a.conj(self.evaluated(h,x,b,e),self.evaluated(k,x,c,f),self.f.label(b,c,u,v))
        for y,n in [(f,self.q),(e,self.q),(c,self.p),(b,self.p)]:out=a.some(y,n,out)
        return out

    def collision(self,h,k,x,u,d):
        s=self.index(x,u,d)
        return self.a.both(self.reading(h,s),self.reading(k,s))

    def result(self,h,k,x,u):
        a=self.a
        w,g,v=a.variables(2633,3)
        hs=[self.collision(h,k,x,w,g),self.label(h,k,x,w,v)]
        rule=a.every(w,self.p,a.every(g,self.q,a.close([],hs,a.eq(u,w))))
        return a.some(v,self.B,a.both(self.label(h,k,x,u,v),rule))

    def theorem(self,select):
        a=self.a
        word,h,k,x,u,d,f=a.variables(2665,7)
        hs=[select.kept(word,h,self.t),select.kept(word,k,self.t),-a.eq(h,k)]
        tag=a.imp(self.collision(h,k,x,u,d),self.result(h,k,x,u))
        pairs=a.every(u,self.p,a.every(d,self.q,tag))
        known=a.every(x,self.p,a.imp(-a.vanishes(f,x),pairs))
        witness=a.some(f,a.codes,a.both(a.at_degree(f,a.d),known))
        return a.all(word,a.every(h,self.N,a.every(k,self.N,a.close([],hs,witness))))


class Audit(Factors,Previous):
    def __init__(self):
        super().__init__()
        Q,sections,self.codes,self.d,self.r=self.variables(2672,5)
        self.select=Kept(self,Q,sections)
        self.view=Fibers(self,*self.args[:2],self.palette,self.prod)

    def parameters(self):
        return [*self.args,self.select.Q,self.select.base,self.codes,self.d,self.r,self.degree,self.zeros]

    def inputs(self):
        top,digit,pos,paint,defined=super().inputs()
        return [top,digit,pos,Binary(self).dy(self.view.t),paint,self.palette.separation(),
                defined,self.prod.cancel()]

    def claim(self,part):
        assert part==self.both(self.view.readable(),self.view.theorem(self.select))
        print('Regular multipliers and the exceptional root cover for two survivors confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
