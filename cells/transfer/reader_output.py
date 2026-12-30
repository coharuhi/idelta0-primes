"""Concrete output bits for both readers. Each long column contributes
eight bits to the word, one in each successive group of H positions.
The short reader obtains its entire word from a single candidate."""
from whole import Writer,dy
from neighbours import together,reverse,iff
from short import *


class Output(Writer):
    def __init__(self,t,level=None):
        super().__init__(t,level)
        self.bits=t.sample.bits
        self.book=t.sample.b
        self.top_place=hyp(self.book.place(self.b,self.N))

    def width(self):
        return twice(twice(twice(W.O))) if self.is_long else self.b

    def coverage(self):return EQ(self.b,mul(self.t.cols,self.width()))

    def position_in_word(self,j,i):
        return add(mul(self.t.cols,i),j) if self.is_long else i

    def read_bit(self,h,a,i):
        p=V(2942)
        addr=add(mul(self.width(),p),i)
        bit=self.bits.bit(self.U,a,addr)
        return Bex(p,suc(h),AND(self.book.place(p,h),bit))

    def project(self,h,j,a,x):
        i=V(2941)
        pos=self.position_in_word(j,i)
        same=iff(self.bits.bit(self.N,x,pos),self.read_bit(h,a,i))
        if self.is_long:same=IF(LT(pos,self.b),same)
        return Ball(i,self.b,same)

    def separate_short(self,separate):
        h,x,z,_,a=vs(6590,5)
        i=V(7088)
        args=[(h,self.top),(a,self.U),(x,self.N),(z,self.N)]
        _,_,lx,lz=given([LT(y,n) for y,n in args])
        first,last=given([self.project(h,None,a,y) for y in (x,z)])
        li=hyp(LT(i,self.b))
        agree=together(inst(first,i,li),reverse(inst(last,i,li)))
        eq=use(many(separate,(x,lx),(z,lz)),intro_all([(i,self.b)],agree))
        return check(self.separated(),intro_all(args,intros([first.f,last.f],eq)))

    def separate_long(self,separate):
        h,x,z,j,a=vs(6590,5)
        i=V(7088)
        v,r=vs(2943,2)
        cols=self.t.cols
        pos=hyp(LT(W.Z,cols))
        args=[(h,self.top),(x,self.N),(z,self.N)]
        _,lx,lz=given([LT(y,n) for y,n in args])
        def apart(j):
            return Ball(a,self.U,IF(self.project(h,j,a,x),-self.project(h,j,a,z)))
        goal=Bex(j,cols,apart(j))
        li=hyp(LT(i,self.b))
        agree=iff(self.bits.bit(self.N,x,i),self.bits.bit(self.N,z,i))
        def digit(_,lr,e):
            # i=cols*v+r. The r-th column controls this bit.
            lower,_=D.under(cols,i,pos,v,r,lr,e)
            lv=le_lt(le_le(D.factor(pos,v),lower),li)
            first,last=given([self.project(h,r,a,y) for y in (x,z)])
            fit=L(e,li)
            def value(proof):return use(inst(proof,v,lv),fit)
            same=together(value(first),reverse(value(last)))
            def match(t):return iff(self.bits.bit(self.N,x,t),self.bits.bit(self.N,z,t))
            here=rw(flip(e),match,same)
            cannot=prove_by_contra(last.f,here,hyp(-agree))
            away=intro_all([(a,self.U)],intro(first.f,cannot))
            return prove_by_contra(-agree,give(goal,r,lr,away),hyp(-goal))
        row=wrap_ex(at(use(at(D.div,cols),pos),i),[v,r],digit)
        eq=use(many(separate,(x,lx),(z,lz)),intro_all([(i,self.b)],row))
        found=prove_by_contra(-goal,eq,hyp(-EQ(x,z)))
        return check(self.separated(),intro_all(args,intros([dy(h),-EQ(x,z)],found)))

    def theorem(self):
        separate=self.bits.separate(self.N,self.b,self.top_place)
        return self.separate_long(separate) if self.is_long else self.separate_short(separate)


class Outputs:
    writer_type=Output

    def prepare_edits(self):
        super().prepare_edits()
        self.outputs=[self.big.theorem(),self.little.theorem()]
        stats('separate the two reader outputs by their actual bits')

    def guards(self):
        return [*super().guards(),self.big.top_place,self.little.top_place,hyp(LT(W.Z,self.cols))]

    def criteria(self):
        facts=super().criteria()
        for rule in self.outputs:facts.remove(hyp(rule.f))
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        for rule in self.outputs:proof=cut(rule,proof)
        return proof
