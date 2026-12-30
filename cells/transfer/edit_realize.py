"""One least positive candidate which matches the edited word and keeps
each defined earlier slot. For a long reader work one column at a time."""
from types import SimpleNamespace
from edit_code import EditCode,EditPlaces,Growth,Book,Radix
from edit_unique import RawSlots,edit_args,unique_edit
from choose_edit import picked,first,dy
from reader_output import Output
from neighbours import together,reverse
from short import *


def matches(r,j,a,c,h,x):
    k,y=vs(8141,2)
    copy=IF(r.slot(c,k,y),r.project(k,j,a,y))
    earlier=Ball(k,h,IF(dy(k),Ball(y,r.N,copy)))
    return AND(r.project(h,j,a,x),earlier)


def compatible(r,j,a):
    c,h,x=vs(8138,3)
    agree=IF(picked(r,c,h,x),matches(r,j,a,c,h,x))
    return AND(LT(W.Z,a),every(edit_args(r,c,h,x),agree))


def chosen_candidate(r,j,a):
    v=V(8153)
    return AND(compatible(r,j,a),-Bex(v,a,compatible(r,j,v)))


class Edited(EditCode):
    def __init__(self,r,m,d,places):
        self.r,self.b,self.bits=r,r.book,r.bits
        self.m,self.limit,self.width,self.d,self.U=m,r.L,r.width(),d,r.U
        self.end=mul(self.width,suc(self.m))
        self.places=places
        self.c,self.h,self.x=vs(8143,3)

    def word_bit(self,x,i):
        return self.bits.bit(self.r.N,x,self.r.position_in_word(self.j,i))

    def request(self,k,i):
        y=V(8146)
        here=AND(EQ(k,self.h),self.word_bit(self.x,i))
        old=Bex(y,self.r.N,AND(self.r.slot(self.c,k,y),self.word_bit(y,i)))
        return OR(here,AND(LT(k,self.h),old))

    def current(self,i):
        value=self.word_bit(self.x,i)
        query=self.request(self.h,i)
        _,a,b=W.expr[query]
        yes=ors(pair(refl(self.h),hyp(value)),b)
        no=absurd(proj(hyp(b),0),pa(15,self.h),value)
        both=cases(hyp(query),proj(hyp(a),1),no)
        return pair(intro(value,yes),intro(query,both))

    def earlier(self,k,y,i,lk,ly,old):
        z=V(8147)
        value=self.word_bit(y,i)
        query=self.request(k,i)
        _,a,b=W.expr[query]
        some_word=-W.expr[-b][2]
        yes=give(some_word,y,ly,pair(old,hyp(value)))
        direct=ors(pair(lk,yes),a,False)
        wrong=absurd(H(flip(proj(hyp(a),0)),lk),pa(15,k),value)
        def unique(lz,data):
            other,bit=split(data)
            eq=use(inst(proj(old,1),z,lz),proj(other,0))
            return rw(flip(eq),lambda v:self.word_bit(v,i),bit)
        both=cases(hyp(query),wrong,get(proj(hyp(b),1),z,unique))
        return pair(intro(value,direct),intro(query,both))

    def project(self,table,k,lk,valid,y,content):
        r=self.r
        i=V(2941)
        li=hyp(LT(i,r.b))
        if r.is_long:
            low=r.position_in_word(self.j,i)
            fit=hyp(LT(low,r.b))
            pc=hyp(LT(W.Z,r.t.cols))
            size=hyp(r.coverage())
            limit=H(size,fit) if size.f>0 else lt_le(fit,size)
            small=le_lt(D.in_sum(mul(r.t.cols,i),self.j),limit)
            bad=lt_le(small,D.times_l(pc,hyp(LE(self.width,i))))
            bound=prove_by_contra(LE(self.width,i),bad,pa(15,mul(r.t.cols,i)))
        else:bound=li
        at_i=inst(use(inst(table,k,lk),valid),i,bound)
        bit=together(content(i),reverse(at_i))
        output=intro(fit.f,bit) if r.is_long else bit
        return check(r.project(k,self.j,self.a,y),intro_all([(i,r.b)],output))

    def for_one(self,table,lh,edit):
        r=self.r
        k,y=vs(8141,2)
        lk,valid,ly,old=given([LT(k,self.h),dy(k),LT(y,r.N),r.slot(self.c,k,y)])
        now=self.project(table,self.h,lh,proj(edit,0),self.x,self.current)
        def past(i):return self.earlier(k,y,i,lk,ly,old)
        value=self.project(table,k,lt_trans(lk,lh),valid,y,past)
        rule=intro_all([(y,r.N)],intro(old.f,value))
        return pair(now,intro_all([(k,self.h)],intro(valid.f,rule)))

    def for_all(self,table,lc,lh,lx,edit):
        r,j,a=self.r,self.j,self.a
        c,h,x=vs(8138,3)
        args=edit_args(r,c,h,x)
        bounds=given([LT(v,n) for v,n in args])
        other=hyp(picked(r,c,h,x))
        first0=[(self.c,lc),(self.h,lh),(self.x,lx)]
        rule=many(self.unique,*first0,*zip([c,h,x],bounds))
        state,slot,word=split(apply(rule,edit,other),3)
        now=self.for_one(table,lh,edit)
        one=rw(state,lambda u:matches(r,j,a,u,self.h,self.x),now)
        two=rw(slot,lambda u:matches(r,j,a,c,u,self.x),one)
        last=rw(word,lambda u:matches(r,j,a,c,h,u),two)
        return intro_all(args,intro(other.f,last))

    def find(self,selected,j):
        r=self.r
        self.j=j
        self.unique=unique_edit(r)
        self.a=V(8148)
        candidate,best=vs(8153,2)
        possible=Bex(candidate,r.U,compatible(r,j,candidate))
        goal=Bex(best,r.U,chosen_candidate(r,j,best))
        def given_edit(lc,lh,lx,edit):
            def built(la,data):
                pos,table=split(data)
                holds=self.for_all(table,lc,lh,lx,edit)
                return give(possible,self.a,la,pair(pos,holds))
            return get(self.realization(),self.a,built)
        instance=wrap_ex(selected,[self.c,self.h,self.x],given_edit)
        return first(instance,best,lambda l,v,u:give(goal,best,l,pair(v,u)))


class TestReader(RawSlots,Output):
    def __init__(self,b,bits,long):
        N,L0,self.b,self.U,cols=vs(8155,5)
        RawSlots.__init__(self,N,L0)
        self.book,self.bits,self.is_long=b,bits,long
        self.t=SimpleNamespace(cols=cols)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    bits=Radix(b,0)
    places=EditPlaces(Growth(b)).lemma()
    m,d,j=vs(8160,3)
    def side(long):
        r=TestReader(b,bits,long)
        e=Edited(r,m,d,places)
        c,h,x=vs(6582,3)
        premise=hyp(some(edit_args(r,c,h,x),picked(r,c,h,x)))
        inputs=e.inputs()
        args=[r.N,r.L,r.b,r.U,m,d]
        if long:
            args.extend([r.t.cols,j])
            inputs.extend(given([LT(W.Z,r.t.cols),EQ(r.b,mul(r.t.cols,e.width))]))
        proof=e.find(premise,j if long else None)
        return close(args,[*inputs,premise],proof)
    finish(pair(side(True),side(False)))


if __name__=='__main__':prove(*sys.argv[1:])
