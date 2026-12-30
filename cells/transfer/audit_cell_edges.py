"""Audit the two bounds for the same clipped cell predicate."""
from audit_packing import Statement
from audit_padded_rows import Padding
from audit_survivors import Kept, Binary
import sys


class Cell:
    def __init__(self,a,K,A,base):
        self.a,self.K,self.A=a,K,A
        self.n,self.Q,self.offset,self.tags=a.variables(7663,4)
        self.args=[self.n,self.Q,self.offset,self.tags]
        self.N=a.mul(A,self.Q)
        self.pad=Padding(a,self.n,a.mul(K,self.Q),self.N,self.offset)
        self.select=Kept(a,self.Q,base)

    def slot(self,y,b,t,u,i,h):
        a,K=self.a,self.K
        x,j=a.variables(7681,2)
        length=a.mul(K,t)
        member=a.some(x,length,self.pad.reaches(a.add(a.mul(length,b),x),h))
        def fresh(mark):
            return a.both(mark(i),-a.some(j,i,mark(j)))
        initial=fresh(lambda s:self.pad.reaches(a.add(a.mul(K,b),s),h))
        later=fresh(lambda s:a.rel(a.add(self.tags,a.add(a.mul(u,K),s)),h))
        return a.conj(self.select.kept(y,h,t),member,
                      a.imp(a.eq(t,a.one),initial),a.imp(a.lt(a.one,t),later))

    def passes(self,y,b,t,d):
        a,K=self.a,self.K
        r,l,u,i,h=a.variables(7683,5)
        slots=a.every(i,l,a.some(h,self.N,self.slot(y,b,t,u,i,h)))
        test=a.conj(a.le(a.sq(r),d),a.le(K,a.add(l,r)),slots)
        tags=a.inc(a.sq(a.sq(a.X)))
        return a.some(r,K,a.some(l,a.inc(K),a.some(u,tags,test)))


class Audit(Statement):
    def __init__(self):
        super().__init__()
        self.K,self.A,self.base=self.variables(7698,3)
        self.cell=Cell(self,self.K,self.A,self.base)

    def parameters(self):return [self.K,self.A,self.base,*self.cell.args]

    def inputs(self):
        Q=self.cell.Q
        return [self.lt(self.zero,self.K),self.lt(self.one,Q),Binary(self).dy(Q),
                self.le(self.A,self.limit),*self.cell.pad.inputs()]

    def claim(self,part):
        f=self.cell
        y,b,d=self.variables(7688,3)
        first=self.close([y,b,d],[self.lt(b,f.Q)],f.passes(y,b,self.one,d))
        w=self.variables(7670,1)[0]
        v=self.variables(7694,1)[0]
        r=self.variables(4700,1)[0]
        end=self.some(r,self.K,self.both(self.le(self.sq(r),v),self.le(self.K,self.add(self.A,r))))
        last=self.close([w,v],[f.passes(w,self.zero,f.Q,v)],end)
        assert part==self.both(first,last),'wrong endpoint or cell condition'
        print('Initial test for every block and final threshold on actual occupied quotients confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
