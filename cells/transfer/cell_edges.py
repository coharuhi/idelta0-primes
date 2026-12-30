"""One bounded cell test for both endpoints. Construct initial slots from
the padded relation and count quotient labels directly on the last cell.
"""
from applied import Applied
from padded_rows import Padding
from survivors import Survivors, interval, dy, Bits
from labels import Labels
from threshold import test
from short import *


class Quotients(Labels):
    """For one word and one tag table, count the high quotients that
    occur at some surviving hole marked in an earlier slot.
    """
    def __init__(self,cell):
        self.cell,self.C=cell,cell.C
        self.word,off,a=vs(7670,3)
        laws=self.C.sum('occupied high quotients',[self.word,off,a],pa(15,self.C.below()),
                        self.indicator(off,a),cell.tag_level)
        self.occupied=self.C.family(laws)

    def occ(self,off,a):return self.occupied(self.word,off,a)

    def source(self,off,i,c):
        f=self.cell
        h=V(7673)
        return Bex(h,f.N,conj(f.cell_tag(self.word,W.Z,f.Q,off,i,h),f.select.kept(self.word,h,f.Q),interval(h,f.Q,c)))

    def used(self,off,a,c):
        i=V(7674)
        return Bex(i,a,self.source(off,i,c))

    def inject_slots(self,off,l,slots,capacity,unique):
        f=self.cell
        A,Q=f.A,f.Q
        w=self.word
        i,h,c,r,j,k=vs(7675,6)
        li=hyp(LT(i,l))
        above=f.above
        pos=lt_trans(pa(6),above)
        dest=Bex(c,A,AND(self.source(off,i,c),-self.used(off,i,c)))
        def got(lh,data):
            kept,_,_,fresh=split(data,4)
            marker,absent=split(use(fresh,above))
            def quotient(_,lr,e):
                low,up=D.under(Q,h,pos,c,r,lr,e)
                inside=pair(low,up)
                less=lt_le(lh,same_le(pa(12,A,Q)))
                clash=le_le(D.times_l(pos,hyp(LE(A,c))),low)
                small=prove_by_contra(LE(A,c),less,clash)
                now=give(self.source(off,i,c),h,lh,pack(marker,kept,inside))
                def earlier(lj,previous):
                    def other(_,data):
                        old,also,there=split(data,3)
                        equal=law(unique,w,k,h,c,f.power,also,kept,there,inside)
                        at_h=rw(equal,lambda t:f.cell_tag(w,W.Z,Q,off,j,t),old)
                        return give(-absent.f,j,lj,at_h)
                    return get(previous,k,other)
                used=self.used(off,i,c)
                conflict=get(hyp(used),j,earlier)
                free=prove_by_contra(used,conflict,absent)
                return give(dest,c,small,pair(now,free))
            return wrap_ex(at(use(at(D.div,Q),pos),h),[c,r],quotient)
        labels=intro_all([(i,l)],get(inst(slots,i,li),h,got))
        return self.inject(off,A,capacity,l,labels)


class Cells:
    tag_level=0

    def prepare(self):pass

    def __init__(self,C,K,A,base):
        self.C,self.K,self.A=C,K,A
        self.n,self.Q,self.offset,self.tags=vs(7663,4)
        self.M,self.N=mul(K,self.Q),mul(A,self.Q)
        self.pad=Padding(C,self.n,self.M,self.N,self.offset)
        self.select=Survivors(C,self.Q,base)
        self.positive=hyp(LT(W.Z,K))
        self.above=hyp(LT(W.O,self.Q))
        self.power=hyp(dy(self.Q))
        self.tag_limit=suc(sq(sq(C.X)))

    def args(self):return [self.n,self.Q,self.offset,self.tags]

    def seed_positive(self):return at(D.zgt,sq(sq(self.C.X)))

    def tag(self,off,i,h):
        return R(add(self.tags,add(mul(off,self.K),i)),h)

    def cell_tag(self,y,b,t,off,i,h):return self.tag(off,i,h)

    def pigeon(self,b,i,h):
        return self.pad.reaches(add(mul(self.K,b),i),h)

    def member(self,b,t,h):
        x=V(7681)
        size=mul(self.K,t)
        return Bex(x,size,self.pad.reaches(add(mul(size,b),x),h))

    def fresh(self,i,mark):
        j=V(7682)
        return AND(mark(i),-Bex(j,i,mark(j)))

    def slot(self,y,b,t,off,i,h):
        bottom=self.fresh(i,lambda a:self.pigeon(b,a,h))
        later=self.fresh(i,lambda a:self.cell_tag(y,b,t,off,a,h))
        return conj(self.select.kept(y,h,t),self.member(b,t,h),
                    IF(EQ(t,W.O),bottom),IF(LT(W.O,t),later))

    def passes(self,y,b,t,d):
        r,l,off,i,h=vs(7683,5)
        K=self.K
        slots=Ball(i,l,Bex(h,self.N,self.slot(y,b,t,off,i,h)))
        return some([(r,K),(l,suc(K)),(off,self.tag_limit)],
                    conj(LE(sq(r),d),LE(K,add(l,r)),slots))

    def initial(self):
        i,h,y,b,d,j=vs(7686,6)
        K,Q=self.K,self.Q
        lb,li=given([LT(b,Q),LT(i,K)])
        x=add(mul(K,b),i)
        limit=D.times_l(self.positive,D.discard(b,Q,lb))
        bound=lt_le(D.add_l(mul(K,b),li),left(D.succmul(K,b),limit))
        chosen=Bex(h,self.N,self.slot(y,b,W.O,W.Z,i,h))
        separate=self.pad.separate()
        def got(lh,edge):
            kept=self.select.unit(y,h)
            # The pigeon in position i itself supplies membership.
            e=pa(10,K)
            prev=rw(flip(e),lambda a:self.pad.reaches(add(mul(a,b),i),h),edge)
            exists=give(self.member(b,W.O,h),i,H(flip(e),li),prev)
            prior=Bex(V(7682),i,self.pigeon(b,V(7682),h))
            def before(lj,row):
                other=add(mul(K,b),j)
                same=apply(at(separate,other,x,h),row,edge)
                return L(cancel_left(same,j,i),lj)
            contradiction=get(hyp(prior),j,before)
            no=prove_by_contra(prior,contradiction,pa(15,i))
            base=intro(EQ(W.O,W.O),pair(edge,no))
            high=self.fresh(i,lambda a:self.cell_tag(y,b,W.O,W.Z,a,h))
            impossible=absurd(hyp(LT(W.O,W.O)),pa(15,W.O),high)
            later=intro(LT(W.O,W.O),impossible)
            return give(chosen,h,lh,pack(kept,exists,base,later))
        filled=get(inst(self.pad.fill(),x,bound),h,got)
        slots=intro_all([(i,K)],filled)
        small=left(flip(pa(9,W.Z)),pa(5,d))
        large=right(flip(pa(1,K)),pa(15,K))
        result=put(self.passes(y,b,W.O,d),[(W.Z,self.positive),(K,next_gt(K)),
                  (W.Z,self.seed_positive())],pack(small,large,slots))
        return gens([y,b,d],intro(lb.f,result))

    def final(self,capacity,bits):
        count=Quotients(self)
        y=count.word
        d,r,l,off=vs(7694,4)
        Q=self.Q
        start=self.passes(y,W.Z,Q,d)
        unique=self.select.separate(bits)
        def hit(lr,_,__,data):
            low,size,slots=split(data,3)
            cap=count.inject_slots(off,l,slots,capacity,unique)
            return give(test(self.K,self.A,d),r,lr,pair(low,le_le(size,D.add_r(cap,r))))
        proof=wrap_ex(hyp(start),[r,l,off],hit)
        return gens([y,d],intro(start,proof))


def prove(C):
    K,A,base=vs(7698,3)
    f=Cells(C,K,A,base)
    small=hyp(LE(A,C.below()))
    facts=[f.positive,f.above,f.power,small,*f.pad.inputs()]
    return close([K,A,base,*f.args()],facts,pair(f.initial(),f.final(small,Bits(C))))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
