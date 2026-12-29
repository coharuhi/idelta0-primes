"""Lemmas for reading triples and pulling distinct labels back to the tape."""
from selector import *
from labels import Labels,tagged,used,fresh


def split_digit(pos,a,b,r,s,lr,ls,e):
    base=D.data(pos)[1]
    first,second=D.data(e)
    u,v=D.under(base,first,pos,a,r,lr,refl(first))
    w,z=D.under(base,second,pos,b,s,ls,refl(second))
    same=D.compare(pos,a,b,u,v,right(flip(e),w),L(flip(e),z))
    last=cancel_left(trans(e,lift(flip(same),lambda x:add(mul(base,x),s))),r,s)
    return same,last


class SlotLabels(Labels):
    """Count labels in tape order. A slot can claim a label only when the
    slice y selected there was the first y to receive it in field order.
    """
    def __init__(self,t):
        self.t,self.C=t,t.C
        off,a,self.c=vs(6460,3)
        laws=self.C.sum('labels read on the advice tape',[self.c,off,a],
                        pa(15,self.C.below()),self.indicator(off,a))
        self.occupied=self.C.family(laws)

    def occ(self,off,a):return self.occupied(self.c,off,a)

    def label(self,off,y,x):return AND(tagged(off,y,x),-used(off,y,x))

    def source(self,off,i,x):
        y,s,z=vs(6463,3)
        t=self.t
        step=t.tape.read(self.c,suc(i),t.triple(y,s,z))
        return some([(y,t.p),(s,t.p),(z,t.p)],AND(step,self.label(off,y,x)))

    def used(self,off,a,x):
        j=V(6466)
        return Bex(j,a,self.source(off,j,x))

    def at_slot(self,off,i):
        x=V(6467)
        return Bex(x,self.t.r,AND(self.source(off,i,x),-self.used(off,i,x)))

    def one_source(self,off,y,w,x,A,B):
        hit,old=split(A)
        hit1,old1=split(B)
        def lt(a):return absurd(give(used(off,w,x),y,a,hit),old1,EQ(y,w))
        def gt(a):return absurd(give(used(off,y,x),w,a,hit1),old,EQ(y,w))
        return tri(y,w,lt,lambda e:e,gt)


class Digits:
    def init_digits(self):
        self.slots=SlotLabels(self)
        self.tape_var=self.slots.c
        self.posp=self.C.high[2]

    def decode(self,c,i):
        y,s,z=vs(6468,3)
        return some([(y,self.p),(s,self.p),(z,self.p)],self.tape.read(c,suc(i),self.triple(y,s,z)))

    def unpack_record(self,k,c,i,item,offset,fn):
        d,y,s,z=vs(offset,4)
        def got(ld,data):
            digit,record=split(data)
            def got0(ly,ls,lz,body):
                code,li,rank,found=split(body,4)
                value=rw(code,lambda w:self.tape.read(c,suc(i),w),digit)
                return fn((y,s,z),(ly,ls,lz),value,(i,li,rank),found)
            return wrap_ex(record,[y,s,z],got0)
        return get(item,d,got)

    def same_triple(self,lc,li,A,B):
        (y,s,z),a,p=A
        (u,v,w),b,q=B
        ok=add_lt(lt_le(li,self.rooms),W.O)
        eq=self.tape.same(lc,ok,self.triple_small(*a),self.triple_small(*b),p,q)
        h,k=split_digit(self.posp,self.join(y,s),self.join(u,v),z,w,a[2],b[2],eq)
        f,g=split_digit(self.posp,y,u,s,v,a[1],b[1],h)
        return f,g,k

    def transfer_label(self,k,lc,entries,off,i,li,point,rank,label):
        # The earlier slot j can carry this label only if it has the same
        # y, hence the same certified prefix count as slot i.
        t=self.slots
        c=t.c
        (y,s,z),bounds,digit=point
        x,j,u,v,w=vs(6471,5)
        def choose(lx,data):
            found=put(t.source(off,i,x),list(zip((y,s,z),bounds)),pair(digit,data))
            occupied=hyp(t.used(off,i,x))
            def before(lj,source):
                small=lt_trans(lj,li)
                def got(lu,lv,lw,entry):
                    test,old=split(entry)
                    eq=t.one_source(off,y,u,x,data,old)
                    def previous(values,bounds0,digit0,rank0,_):
                        e=self.same_triple(lc,small,((u,v,w),(lu,lv,lw),test),(values,bounds0,digit0))[0]
                        moved=rw(flip(trans(eq,e)),lambda a:self.howmany(k).graph(a,j),rank0[2])
                        same=self.howmany(k).same(y,rank,(j,rank0[1],moved))
                        return L(flip(same),lj)
                    return self.unpack_record(k,c,j,inst(entries,j,small),6476,previous)
                return wrap_ex(source,[u,v,w],got)
            clash=get(occupied,j,before)
            absent=prove_by_contra(occupied.f,clash,pa(15,i))
            return give(t.at_slot(off,i),x,lx,pair(found,absent))
        return get(label,x,choose)

    def reject_all(self,off,all_slots):
        # r <= r+1 <= (r+1)^2 <= H <= H^12
        C=self.C
        small=le_le(weak_lt(next_gt(self.r)),le_le(D.factor(at(D.zgt,self.r),self.length),self.space))
        for i in range(2):small=le_le(small,D.factor(C.high[i],squares(C.H,i)))
        small=le_le(small,D.factor(C.high[2],self.p))
        small=le_le(small,D.factor(C.high[2],self.P))
        le=self.slots.inject(off,self.r,small,self.length,all_slots)
        return le,next_gt(self.r)
