"""Insert the bounded public reader and derive the long assignment.
Only operational rows retain a long mark in R. A public long key is any
number below 2*p^4*H*X^4. All p slices share its test and orientation.
"""
from unshift import Unshift, new_labels, used
from ledger import SliceTests
from slices import *


class Indexed(Unshift):
    sample_class=SliceTests

    def __init__(self,C):
        s=self.sample=self.sample_class(C.kit)
        self.slice_assignment=self.prepare_assignment(s)
        stats('long predictions from the public menu')
        super().__init__(C)
        assert s.p==self.p and s.U==self.D and s.P==self.P
        assert s.long_offset(W.O,W.O)==self.long_offset(W.O,W.O)
        self.cap=s.capacity
        self.fits=hyp(LE(self.cap,C.codes))
        self.ample=hyp(LE(mul(self.big.unit,self.cap),self.big.N))
        self.banks=hyp(self.polynomials())
        self.prepare_records()
        self.material=hyp(self.records())

    def prepare_assignment(self,s):return s.prove_slices()

    def prepare_records(self):pass

    def long(self,k):
        if self.long_mark==V(6811):
            return R(self.long_mark,k)  # the operational rows
        return LT(k,self.cap)

    def all_args(self):
        names=super().all_args()
        names.remove(self.long_mark)
        return names+list(self.sample.params)

    def guards(self):
        return [*super().guards(),*self.sample.guards,self.fits,self.ample]

    def polynomials(self):
        h,y=vs(7131,2)
        o=self.long_offset(h,y)
        body=conj(*[W.sub(f,self.isolation.o,o) for f in self.claim_tables])
        return every([(h,self.cap),(y,self.p)],body)

    def injections(self,a,k,g):
        z=V(6842)
        n=self.D
        def injection(tag,src,dst):
            slots=new_labels(tag,n,n,lambda i:probe(self.C,src,i))
            legal=Ball(z,n,IF(used(tag,n,z),probe(self.C,dst,z)))
            return slots,legal
        return [*injection(a,k,g),*injection(add(a,n),add(g,self.P),add(k,self.P))]

    def record_args(self):
        s=self.sample
        U=self.C.codes
        return [(s.g,U),(V(6841),U),(s.seed,U),*[(q,s.d) for q in s.A],(s.f,s.L)]

    def records(self):
        k=V(6814)
        s=self.sample
        raw=conj(*self.injections(V(6841),k,s.g),s.inside.f,s.operational.f)
        return Ball(k,self.C.codes,IF(self.rows0.long(k),some(self.record_args(),raw)))

    def full_assignment(self):
        k,y,h=vs(6814,3)
        U=self.C.codes
        s=self.sample
        lk,mark=given([LT(k,U),self.rows0.long(k)])
        def result(h):
            return AND(self.long(h),self.long_entry(k,h,y))
        covered=Bex(h,U,result(h))
        def unpack(lg,la,ls,l0,l1,l2,lf,data):
            *labels,where,tests=split(data,2+len(self.injections(V(6841),k,s.g)))
            # Specialize the slice proof at the witnesses from this record.
            controls=self.slice_assignment
            for witness in [l0,l1,l2,where,lf,tests]:
                controls=cut(witness,controls)
            def got(lh,predictions):
                ly=hyp(LT(y,self.p))
                left,right=split(many(self.banks,(h,lh),(y,ly)))
                entry=pack(left,right,inst(predictions,y,ly))
                ledgers=intro_all([(y,self.p)],entry)
                proof=put(self.long_entry(k,h,y),[(s.g,lg),(V(6841),la)],pack(*labels,ledgers))
                return give(covered,h,lt_le(lh,self.fits),pair(lh,proof))
            return get(controls,h,got)
        row=use(inst(self.material,k,lk),mark)
        wrapped=wrap_ex(row,[t for t,_ in self.record_args()],unpack)
        answer=intro_all([(k,U)],intro(mark.f,wrapped))
        return check(self.assignments()[1].f,answer)

    def reader_room(self):
        # The complete range fits when its upper endpoint fits.
        h=V(6602)
        entry=hyp(self.long(h))
        posB=lt_trans(pa(6),self.C.one)
        posX=parts(self.sample.topX,[0,0])
        le=D.times_l(product(posB,posX),lt0(entry))
        answer=intro_all([(h,self.C.codes)],intro(entry.f,le_le(le,self.ample)))
        return check(self.big.needs()[1].f,answer)

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.assignments()[1])
        facts.remove(self.big.needs()[1])
        return [*facts,self.sample.public,self.banks,self.material]

    def conflict(self):
        assigned=self.full_assignment()
        fits=self.reader_room()
        stats('supply the same long key at every slice')
        absurd0=self.blocked(self.decoded())
        return close([],self.criteria(),cut(fits,cut(assigned,absurd0)))


def prove(C):
    t=Indexed(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
