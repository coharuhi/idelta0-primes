"""Recognize occupied colours at all words, blocks, scales and points."""
from audit_cell_slots import CellSlots,Cell
from audit_representatives import Palette,Proposed,Statement,Factors
import sys


class RankedCell(Cell):
    def __init__(self,a,K,A,base):
        super().__init__(a,K,A,base)
        self.palette=Palette(a,self.N,self.tags)

    def members(self,y,b,t):return CellSlots(self,y,b,t,self.a.p)

    def occupied(self,y,b,t,s,z):
        a=self.a
        h,=a.variables(7808,1)
        member=self.members(y,b,t).member(h)
        return a.some(h,self.N,a.both(member,self.palette.paint(s,h,z)))

    def read_count(self,block):
        a=self.a
        y,b,t,s=a.variables(7831,4)
        weight=lambda z,v:a.bit(self.occupied(y,b,t,s,z),v)
        self.graph=a.counter('occupied colours of padded cells',block,[y,b,t,s],a.p,a.one,weight,
                            extra=[self.K,self.A,self.select.base,*self.args])

    def tag(self,y,b,t,s,i,h):
        a=self.a
        z,=a.variables(7809,1)
        data=a.both(self.palette.paint(s,h,z),self.graph(z,i,y,b,t,s))
        return a.both(a.lt(i,a.B),a.some(z,a.p,data))

    def slot(self,y,b,t,s,i,h):
        a,K=self.a,self.K
        j,=a.variables(7682,1)
        def fresh(mark):
            return a.both(mark(i),-a.some(j,i,mark(j)))
        early=fresh(lambda v:self.pad.reaches(a.add(a.mul(K,b),v),h))
        late=fresh(lambda v:self.tag(y,b,t,s,v,h))
        both=a.both(a.imp(a.eq(t,a.one),early),a.imp(a.lt(a.one,t),late))
        kept,here=a.pair(self.members(y,b,t).member(h))
        return a.conj(kept,here,both)

    def passes(self,y,b,t,d):
        a,K=self.a,self.K
        r,l,s,i,h=a.variables(7683,5)
        filled=a.every(i,l,a.some(h,self.N,self.slot(y,b,t,s,i,h)))
        test=a.conj(a.le(a.sq(r),d),a.le(K,a.add(l,r)),filled)
        return a.some(r,K,a.some(l,a.inc(K),a.some(s,a.p,test)))


class Audit(Factors,Statement):
    def __init__(self):
        super().__init__()
        self.codes,self.d,self.r,self.l,self.address=self.variables(7766,5)
        self.K,self.A,self.base=self.variables(7698,3)
        self.y,self.b,self.t=self.variables(7835,3)
        self.cell=RankedCell(self,self.K,self.A,self.base)

    def parameters(self):
        return [self.K,self.A,self.base,*self.cell.args,self.y,self.b,self.t,
                self.codes,self.d,self.r,self.l,self.address,self.degree,self.zeros]

    def inputs(self):return [self.lt(self.zero,self.t)]

    def claim(self,part):
        block,selection,other=self.unpair(part,3)
        f=self.cell
        f.read_count(block)
        slots=f.members(self.y,self.b,self.t)
        assert selection==slots.result()
        proposed=Proposed(self,slots,self.l,self.address)
        a,=self.variables(7830,1)
        hs=[self.lt(self.one,self.t),self.le(self.l,self.K),self.le(self.K,self.H),self.le(self.d,self.H),
            *self.division(),f.palette.defined(),f.palette.separation(),*proposed.conditions()]
        bound=self.every(a,slots.limit,self.imp(slots.best(a),self.le(self.l,a)))
        assert other==self.close([],hs,self.both(slots.reaches(self.l),bound))
        assert self.bounded[abs(other)]
        print('Padded members, common colour counter, selection and converse above scale one confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
