"""Rebuild the arithmetic formulas needed for counting polynomial divisors."""
from audit_residue_field import Polynomials,Syntax
import sys


class Incidence(Polynomials):
    def primary(self,f,p):
        a=self.a
        u,=a.variables(2892,1)
        test=a.imp(a.lt(a.one,u),a.imp(self.divides(u,f),self.divides(p,u)))
        return a.conj(self.irreducible(p),a.lt(a.one,f),a.every(u,a.inc(f),test))

    def label(self,f,i):
        a=self.a
        p,=a.variables(2930,1)
        return a.some(p,a.inc(f),a.conj(self.primary(f,p),self.dy(i),a.le(a.double(i),p)))

    def slot(self,m,j,f,i):return self.a.eq(j,self.a.add(self.a.mul(m,f),i))

    def mark(self,m,g,j):
        a=self.a
        f,i=a.variables(2931,2)
        return a.some(f,a.double(m),a.some(i,m,a.conj(self.slot(m,j,f,i),self.label(f,i),self.divides(f,g))))

    def grow(self,m,g,k):
        a=self.a
        h,b,e,c=a.variables(4000,4)
        i,j=a.variables(2933,2)
        width=a.double(a.mul(m,m))
        new,old=self.mark(m,g,j),self.mark(m,h,j)
        hit=a.some(i,m,a.conj(a.eq(j,a.add(c,i)),self.dy(i),a.lt(i,e)))
        step=a.every(j,width,a.both(a.imp(old,new),self.bits.iff(a.both(new,-old),hit)))
        body=a.conj(self.leading(h,b),self.dy(e),a.eq(k,a.mul(e,b)),a.le(a.add(c,m),width),step)
        for t,n in [(c,a.inc(width)),(e,a.inc(m)),(b,a.inc(m)),(h,g)]:body=a.some(t,n,body)
        return body

    def rows(self):
        a=self.a
        m,j=a.variables(2939,1)[0],a.variables(2934,1)[0]
        empty=a.close([m,j],[],-self.mark(m,a.one,j))
        m,g,k=a.variables(4010,3)
        gs=[self.dy(m),a.lt(a.one,g),a.lt(g,a.double(m)),self.leading(g,k)]
        delta=a.close([m,g,k],gs,self.grow(m,g,k))
        m,j,f,i,g=a.variables(4020,5)
        gs=[a.lt(a.zero,m),a.lt(f,a.double(m)),a.lt(i,m),self.slot(m,j,f,i),self.label(f,i)]
        fixed=a.close([m,j,f,i],gs,a.all(g,self.bits.iff(self.mark(m,g,j),self.divides(f,g))))
        return empty,delta,fixed

    def products(self):
        a=self.a
        f,e,c,d,q,r,x,y=a.variables(4030,8)
        gs=[self.leading(f,e),self.dy(c),a.eq(a.mul(e,c),d)]
        graph=self.times(f,q,x)
        image=a.some(x,a.double(d),a.conj(self.leading(x,d),self.divides(f,x),graph))
        source=a.some(q,a.double(c),a.both(self.leading(q,c),graph))
        forward=a.close([q],[self.leading(q,c)],image)
        back=a.close([x],[self.leading(x,d),self.divides(f,x)],source)
        both=a.close([f,e,c,d],gs,a.both(forward,back))
        function=a.close([f,q,x,y],[graph,self.times(f,q,y)],a.eq(x,y))
        f,q,r,x=a.variables(2771,4)
        cancel=a.close([f,q,r,x],[a.lt(a.zero,f),self.times(f,q,x),self.times(f,r,x)],a.eq(q,r))
        return a.conj(both,function,cancel)

    def uniqueness(self):
        a=self.a
        p,B,f,g,k=a.variables(4050,5)
        gs=[self.primary(f,p),self.primary(g,p),self.leading(f,k),self.leading(g,k)]
        same=a.close([p,B,f],[],a.every(g,B,a.every(k,B,a.close([],gs,a.eq(f,g)))))
        s,f,p=a.variables(4070,3)
        gs=[a.lt(a.zero,s),self.primary(f,p),self.leading(f,a.mul(s,s)),a.lt(p,f)]
        tiny=a.close([s,f,p],gs,a.lt(p,a.double(s)))
        return same,tiny

    def statement(self):
        a=self.a
        e,b,c=a.variables(4080,3)
        gs=[self.dy(e),self.dy(b),a.le(e,b)]
        quotient=a.close([e,b],gs,a.some(c,a.inc(b),a.both(self.dy(c),a.eq(a.mul(e,c),b))))
        x,=a.variables(2682,1)
        t,=a.variables(2680,1)
        locate=a.close([x],[a.lt(a.zero,x)],a.some(t,a.inc(x),self.leading(x,t)))
        return a.conj(*self.rows(),self.products(),*self.uniqueness(),quotient,locate)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Incidence(a,*a.variables(3860,2)).statement()
    print('Row differences, monic products, primary uniqueness and the proper-prime bound confirmed.')
