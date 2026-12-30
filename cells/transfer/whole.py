"""Connect the two guarded readers to recovery of complete words.
The data need match only the requested value and the earlier defined slots.
"""
from choose_edit import *


class Writer(Decoder):
    def separated(self):
        h,x,z,j,a=vs(6590,5)
        U,N=self.U,self.N
        if not self.is_long:
            body=chain(self.project(h,None,a,x),self.project(h,None,a,z),EQ(x,z))
            return every([(h,self.top),(a,U),(x,N),(z,N)],body)
        apart=Ball(a,U,IF(self.project(h,j,a,x),-self.project(h,j,a,z)))
        return every([(h,self.top),(x,N),(z,N)],chain(dy(h),-EQ(x,z),Bex(j,self.t.cols,apart)))

    def required(self,o,h,x):
        j,a=vs(6595,2)
        if self.is_long:
            match=IF(self.t.desired(j,a),self.project(h,j,a,x))
            return every([(j,self.t.cols),(a,self.U)],match)
        return Ball(a,self.U,IF(self.t.target(o,a),self.project(h,None,a,x)))

    def fits_edit(self,o):
        c,h,x,j,w=vs(6597,5)
        old=Ball(j,h,IF(dy(j),Ball(w,self.N,IF(self.slot(c,j,w),self.required(o,j,w)))))
        both=AND(self.required(o,h,x),old)
        return every([(c,self.N),(h,self.top),(x,self.N)],IF(picked(self,c,h,x),both))

    def room(self,k):return LE(mul(self.unit,suc(k)),self.N)

    def needs(self):
        t=self.t
        g=V(6602)
        if self.is_long:
            every0=Ball(g,self.U,IF(t.long(g),self.room(g)))
            return given([self.separated(),every0,self.fits_edit(None)])
        def branch(side):
            q=suc(twice(g)) if side else twice(g)
            return AND(self.room(q),self.fits_edit(t.short_offset(self.i,g,side)))
        tested=Ball(g,self.U,IF(t.seen(suc(self.i),g),AND(branch(False),branch(True))))
        return given([self.separated(),Ball(self.i,t.T0,tested)])

    def parse_unique(self,h,k,c,x,lc,small,other):
        # Equality of addresses fixes first the slot, then the control
        # and the advice digit. This also covers malformed descriptions.
        z,w,h1,k1,c1=vs(6603,5)
        position=add(mul(h,self.N),self.code(k,c))
        def unwrap(lz,lw,data):
            ez,ew,entry=split(data,3)
            def got(lh1,lk1,lc1,contents):
                eq,below,test=split(contents,3)
                direct=combine(flip(eq),ez,lift(pa(12,h,self.N),lambda a:add(a,self.code(k,c))))
                pos=le_lt(pa(5,self.code(k,c)),small)
                a,b=split_digit(pos,h1,h,self.code(k1,c1),self.code(k,c),below,small,direct)
                same_k,same_c=split_digit(le_lt(pa(5,c),lc),k1,k,c1,c,lc1,lc,b)
                p=rw(ew,lambda v:self.test(h1,k1,c1,v),test)
                q=rw(a,lambda v:self.test(v,k1,c1,x),p)
                r=rw(same_k,lambda v:self.test(h,v,c1,x),q)
                return rw(same_c,lambda v:self.test(h,k,v,x),r)
            return wrap_ex(entry,[h1,k1,c1],got)
        return wrap_ex(check(self.raw(position,x),other),[z,w],unwrap)

    def raw_read(self,h,k,c,x,lh,lk,lc,small,test):
        addr=add(mul(h,self.N),self.code(k,c))
        eq=lift(pa(12,h,self.N),lambda a:add(a,self.code(k,c)))
        body=put(self.parse(addr,x),[(h,lh),(k,lk),(c,lc)],pack(eq,small,test))
        return put(self.raw(addr,x),[(addr,next_gt(addr)),(x,next_gt(x))],pack(refl(addr),refl(x),body))

    def long_word(self,k,c,answers,sep,h,lh,valid,x,lx,actual,z,lz,second):
        j,a=vs(6560,2)
        u,b,w=vs(6608,3)
        t=self.t
        lj=hyp(LT(j,t.cols))
        def true(la,data):
            flag,ans,only=split(data,3)
            val=use(many(actual,(j,lj),(u,la)),flag)
            body=AND(t.answer(k,c,j,a),self.project(h,j,a,x))
            return give(Bex(a,self.U,body),u,la,pair(ans,val))
        test=intro_all([(j,t.cols)],get(inst(answers,j,lj),u,true))
        neq=hyp(-EQ(x,z))
        wrong=apply(many(sep,(h,lh),(x,lx),(z,lz)),valid,neq)
        def where(lb,apart):
            def intended(lu,data):
                ref,ans,only=split(data,3)
                px=use(many(actual,(b,lb),(u,lu)),ref)
                notz=use(inst(apart,u,lu),px)
                def candidate(lw,entry):
                    ok,pz=split(entry)
                    eq=use(inst(only,w,lw),ok)
                    also=rw(eq,lambda v:self.project(h,b,v,z),pz)
                    return absurd(also,notz,LT(W.Z,W.Z))
                return get(inst(second,b,lb),w,candidate)
            return get(inst(answers,b,lb),u,intended)
        contradiction=get(wrong,b,where)
        return test,prove_by_contra(neq.f,contradiction,pa(15,W.Z))

    def short_word(self,k,c,reading,sep,h,lh,valid,x,lx,actual,z,lz,second):
        u,lu,ref,trial,only=reading
        a,b=V(6561),V(6612)
        px=use(inst(actual,u,lu),ref)
        body=AND(self.t.single(self.side(k),c,a),self.project(h,None,a,x))
        test=give(Bex(a,self.U,body),u,lu,pair(trial,px))
        def candidate(lb,data):
            other,pz=split(data)
            eq=use(inst(only,b,lb),other)
            also=rw(eq,lambda v:self.project(h,None,v,z),pz)
            return apply(many(sep,(h,lh),(u,lu),(x,lx),(z,lz)),px,also)
        return test,get(second,b,candidate)

    def read_word(self,k,c,lk,lc,small,reading,sep,h,lh,valid,x,lx,actual):
        z=V(6567)
        lz=hyp(LT(z,self.N))
        loc=add(mul(h,self.N),self.code(k,c))
        alt=hyp(self.raw(loc,z))
        second=self.parse_unique(h,k,c,z,lc,small,alt)
        show_word=self.long_word if self.is_long else self.short_word
        test,eq=show_word(k,c,reading,sep,h,lh,valid,x,lx,actual,z,lz,second)
        raw=self.raw_read(h,k,c,x,lh,lk,lc,small,test)
        return check(self.slot(self.code(k,c),h,x),pair(raw,intro_all([(z,self.N)],intro(alt.f,eq))))

    def exclude(self,chosen,k,c,lk,lc,reading,sep,capacity,aligned):
        old,h,x=vs(6613,3)
        j,w=vs(407,2)
        state=self.code(k,c)
        size=lt_le(D.under(self.unit,state,le_lt(pa(5,c),lc),k,c,lc,refl(state))[1],capacity)
        def edit(lo,lh,lx,selection):
            valid,fail,*_=split(selection,5)
            here,earlier=split(use(many(aligned,(old,lo),(h,lh),(x,lx)),selection))
            def write(t,lt,gate,y,ly,p):
                return self.read_word(k,c,lk,lc,size,reading,sep,t,lt,gate,y,ly,p)
            value=write(h,lh,valid,x,lx,here)
            lj=hyp(LT(j,h))
            dyj=hyp(dy(j))
            lw=hyp(LT(w,self.N))
            old0=hyp(self.slot(old,j,w))
            actual=use(inst(use(inst(earlier,j,lj),dyj),w,lw),old0)
            also=write(j,lt_trans(lj,lh),dyj,w,lw,actual)
            keep=intro_all([(j,h)],intro(dyj.f,intro_all([(w,self.N)],intro(old0.f,also))))
            possible=give(-fail.f,state,size,pair(value,keep))
            return absurd(possible,fail,LT(W.Z,W.Z))
        return wrap_ex(chosen,[old,h,x],edit)

    def long_failure(self,chosen,conditions,success):
        sep,space,match=conditions
        k,c=vs(6616,2)
        def get0(lk,data):
            mark,read=split(data)
            room=use(inst(space,k,lk),mark)
            return get(read,c,lambda lc,answers:self.exclude(chosen,k,c,lk,lc,answers,sep,room,match))
        return get(success,k,get0)

    def short_failure(self,all_edits,conditions,success):
        t=self.t
        sep,tests=conditions
        i=self.i
        g,c,u=vs(6618,3)
        def get0(li,lg,data):
            mark,which=split(data)
            edit=at(all_edits,i)
            pre,post=split(use(many(tests,(i,li),(g,lg)),mark))
            def side(second,rule,read):
                bound,match=split(rule)
                k=suc(twice(g)) if second else twice(g)
                twice0=twice_lt(lg)
                if second:
                    inc=D.add_l(self.U,lg)
                    lk=le_lt(D.discard(twice(g),add(self.U,g),add_lt(lg,g)),inc)
                else:lk=twice0
                offset=t.short_offset(i,g,second)
                eq=t.C.norm(offset,self.side(k))
                def words(lc,lu,body):
                    flag,hit,only=split(body,3)
                    trial=rw(eq,lambda o:t.single(o,c,u),hit)
                    v=V(6494)
                    check_all=lambda o:Ball(v,self.U,IF(t.single(o,c,v),EQ(v,u)))
                    query=rw(eq,check_all,only)
                    return self.exclude(edit,k,c,lk,lc,(u,lu,flag,trial,query),sep,bound,match)
                return wrap_ex(read,[c,u],words)
            a,b=W.expr[which.f][1:]
            return cases(which,side(False,pre,hyp(a)),side(True,post,hyp(b)))
        return wrap_ex(success,[i,g],get0)

class EditProof:
    def prepare_edits(self):
        self.level=V(6558)
        writer=getattr(self,'writer_type',Writer)
        self.big=writer(self)
        self.little=writer(self,self.level)
        self.chosen_long=first_edit(self.big,self.big.missed())
        self.chosen_short=gen(self.level,first_edit(self.little,self.little.missed()))
        self.numbers=[*self.big.numeric,*self.little.numeric]

    def word_params(self):return [*self.big.args(),*self.little.args()]

    def word_inputs(self):return [*self.big.needs(),*self.little.needs()]

    def blocked(self,success):
        one,two=self.restore()
        long=self.big.long_failure(self.chosen_long,self.big.needs(),hyp(two))
        stats('long description supplies an impossible edit')
        short=self.little.short_failure(self.chosen_short,self.little.needs(),hyp(one))
        stats('short description supplies an impossible edit')
        return cases(success,short,long)


class Endgame(EditProof,Columns):
    def __init__(self,C):
        Columns.__init__(self,C)
        self.prepare_edits()

    def args(self):return [*self.parameters(),*self.geometry(),*self.word_params()]


def prove(C):
    t=Endgame(C)
    success=hyp(OR(*t.restore()))
    clash=t.blocked(success)
    not_both=prove_by_contra(success.f,clash,pa(15,W.Z))
    return close(t.args(),[t.two,t.space,*t.numbers],pack(t.raw_family,close([],t.word_inputs(),not_both)))


if __name__=='__main__':export(prove,*sys.argv[1:])
