"""Recognize the bounded representatives of a cell and the converse bound.
Read the prefix graph only from the totality clause and verify all uses.
"""
from audit_slots import Slots
from audit_roots import Statement,Factors
import sys


class Palette:
    def __init__(self,a,N,base):self.a,self.N,self.base=a,N,base

    def raw(self,s,h,z):
        a=self.a
        return a.rel(a.add(self.base,a.add(a.mul(h,a.p),s)),z)

    def paint(self,s,h,z):
        a=self.a
        v,=a.variables(7772,1)
        return a.both(self.raw(s,h,z),-a.some(v,z,self.raw(s,h,v)))

    def defined(self):
        a=self.a
        v,s,h=a.variables(7772,3)
        return a.every(h,self.N,a.every(s,a.p,a.some(v,a.p,self.raw(s,h,v))))

    def separation(self):
        a=self.a
        f,s,z,h,k=a.variables(7775,5)
        eq=a.both(self.paint(s,h,z),self.paint(s,k,z))
        cover=a.every(s,a.p,a.every(z,a.p,a.imp(eq,a.vanishes(f,s))))
        cert=a.some(f,a.codes,a.both(a.at_degree(f,a.d),cover))
        return a.every(h,self.N,a.every(k,self.N,a.imp(-a.eq(h,k),cert)))


class Proposed:
    def __init__(self,a,cell,l,base):self.a,self.cell,self.l,self.base=a,cell,l,base

    def mark(self,i,h):
        a=self.a
        return a.both(self.cell.member(h),a.rel(a.add(self.base,i),h))

    def chosen(self,i,h):
        a=self.a
        v,=a.variables(7780,1)
        return a.both(self.mark(i,h),-a.some(v,h,self.mark(i,v)))

    def conditions(self):
        a,l,N=self.a,self.l,self.cell.N
        v,i,j,h=a.variables(7780,4)
        same=a.close([],[self.chosen(i,h),self.chosen(j,h)],a.eq(i,j))
        return [a.every(i,l,a.some(v,N,self.mark(i,v))),
                a.every(i,l,a.every(j,l,a.every(h,N,same)))]


class ColourSlots(Slots):
    def __init__(self,a,palette,base):
        super().__init__(a,a.K,a.p,palette.N)
        self.palette,self.base=palette,base

    def member(self,h):return self.a.rel(self.base,h)

    def occupied(self,s,z):
        a=self.a
        h,=a.variables(7808,1)
        return a.some(h,self.N,a.both(self.member(h),self.palette.paint(s,h,z)))

    def read_count(self,block):
        a=self.a
        s,=a.variables(7807,1)
        self.graph=a.counter('occupied colours',block,[s],a.p,a.one,
                            lambda z,v:a.bit(self.occupied(s,z),v),
                            extra=[self.palette.base,self.N,self.base])

    def tag(self,s,i,h):
        a=self.a
        z,=a.variables(7809,1)
        data=a.both(self.palette.paint(s,h,z),self.graph(z,i,s))
        return a.both(a.lt(i,a.B),a.some(z,a.p,data))

    def slot(self,s,i,h):
        a=self.a
        j,=a.variables(7710,1)
        return a.conj(self.member(h),self.tag(s,i,h),-a.some(j,i,self.tag(s,j,h)))


class Audit(Factors,Statement):
    def __init__(self):
        super().__init__()
        self.codes,self.d,self.r,self.l,self.address=self.variables(7766,5)
        self.N,self.source,self.base=self.variables(7796,3)

    def parameters(self):
        return [self.K,self.N,self.base,self.l,self.source,self.address,
                self.codes,self.d,self.r,self.degree,self.zeros]

    def inputs(self):return [self.le(self.l,self.K),self.le(self.K,self.H),self.le(self.d,self.H)]

    def claim(self,part):
        block,selection,other=self.unpair(part,3)
        palette=Palette(self,self.N,self.address)
        slots=ColourSlots(self,palette,self.base)
        slots.read_count(block)
        assert selection==slots.result()
        proposed=Proposed(self,slots,self.l,self.source)
        a,=self.variables(7830,1)
        hs=[*self.division(),palette.defined(),palette.separation(),*proposed.conditions()]
        bound=self.every(a,slots.limit,self.imp(slots.best(a),self.le(self.l,a)))
        assert other==self.close([],hs,self.both(slots.reaches(self.l),bound))
        assert self.bounded[abs(other)]
        print('Ranked colours, canonical representatives and converse for any bounded selection confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
