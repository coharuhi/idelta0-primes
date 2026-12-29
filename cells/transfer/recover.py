"""Recover all long coefficient columns, one at a time, and the short word.

All information used by a reader is in the predicates answer() and single().
The predicates referring to the intended row occur only in correctness proofs.
"""
from triple import *


class Recovery(Digits):
    def init_recovery(self):
        self.init_digits()
        self.cols,self.intended,self.fit_base,self.label_base=vs(6480,4)

    def geometry(self):return [self.cols,self.intended,self.fit_base,self.label_base]

    def desired(self,j,a):return R(add(self.intended,j),a)

    def address_column(self,j,a):return add(mul(j,self.C.codes),a)

    def fit(self,j,a,y,u):
        low=add(self.fit_base,mul(self.address_column(j,a),self.p))
        return R(add(low,y),u)

    def off_pair(self,j,a,w):
        return add(self.label_base,mul(self.address_column(self.address_column(j,a),w),self.p))

    def constraints(self):
        k,j,a,y,u,w=vs(6484,6)
        U=self.C.codes
        actual=Ball(j,self.cols,Bex(a,U,self.desired(j,a)))
        target=self.target(self.long_offset(k,y),u)
        fixed=every([(k,U),(j,self.cols),(a,U),(y,self.p),(u,U)],
                    chain(self.long(k),self.desired(j,a),target,self.fit(j,a,y,u)))
        cap=fresh(self.off_pair(j,a,w),self.r,y)
        split0=every([(j,self.cols),(a,U),(w,U),(y,self.p),(u,U)],
                     chain(-EQ(a,w),self.fit(j,a,y,u),self.fit(j,w,y,u),cap))
        return given([actual,fixed,split0])

    def single(self,o,c,u):
        s,z=vs(6490,2)
        return some([(s,self.p),(z,self.p)],AND(EQ(c,self.join(s,z)),self.trial(o,s,z,u)))

    def short_read(self,o):
        c,u,v=vs(6492,3)
        only=Ball(v,self.C.codes,IF(self.single(o,c,v),EQ(v,u)))
        body=conj(self.target(o,u),self.single(o,c,u),only)
        return some([(c,self.P),(u,self.C.codes)],body)

    def answer(self,k,c,j,w):
        i,y,s,z,u=vs(6495,5)
        hit=self.tape.read(c,suc(i),self.triple(y,s,z))
        test=self.trial(self.long_offset(k,y),s,z,u)
        row=some([(y,self.p),(s,self.p),(z,self.p),(u,self.C.codes)],
                 conj(hit,test,self.fit(j,w,y,u)))
        return Ball(i,self.length,row)

    def long_read(self,k):
        c,j,a,w=vs(6500,4)
        only=Ball(w,self.C.codes,IF(self.answer(k,c,j,w),EQ(w,a)))
        got=conj(self.desired(j,a),self.answer(k,c,j,a),only)
        return Bex(c,self.tape.size,Ball(j,self.cols,Bex(a,self.C.codes,got)))

    def restore(self):
        i,g,k=vs(6504,3)
        def pick0(side):return self.short_read(self.short_offset(i,g,side))
        valid=AND(self.seen(suc(i),g),OR(pick0(False),pick0(True)))
        left0=some([(i,self.T0),(g,self.C.codes)],valid)
        right0=Bex(k,self.C.codes,AND(self.long(k),self.long_read(k)))
        return left0,right0

    def correct(self,k,lk,tag,j,lj,a,la,desired,fixed,y,ly,u,lu,target):
        proof=many(fixed,(k,lk),(j,lj),(a,la),(y,ly),(u,lu))
        return apply(proof,tag,desired,target)

    def answer_true(self,k,c,entries,j,a,correct):
        i=V(6495)
        li=hyp(LT(i,self.length))
        def unpacked(point,bounds,digit,rank,found):
            y,s,z=point
            u=V(6507)
            def got(lu,data):
                ref,trial,only=split(data,3)
                fit=correct(y,bounds[0],u,lu,ref)
                slot=inst(hyp(self.answer(k,c,j,a)),i,li).f
                return put(slot,[*zip(point,bounds),(u,lu)],pack(digit,trial,fit))
            return get(found,u,got)
        body=self.unpack_record(k,c,i,inst(entries,i,li),6508,unpacked)
        return intro_all([(i,self.length)],body)

    def contender(self,k,c,lc,i,li,point,only,j,w,answer):
        # The reader is allowed to give a separate witness at each slot.
        # Tape uniqueness identifies the triple. Then the score identifies u.
        y,s,z=point[0]
        u0,s0,z0,b=vs(6512,4)
        def got(ly,ls,lz,lb,data):
            other,tried,ok=split(data,3)
            alt=((u0,s0,z0),(ly,ls,lz),other)
            ey,es,ez=self.same_triple(lc,li,alt,point)
            def hit(t,m,n):return self.trial(self.long_offset(k,t),m,n,b)
            first=rw(ey,lambda t:hit(t,s0,z0),tried)
            second=rw(es,lambda t:hit(y,t,z0),first)
            third=rw(ez,lambda t:hit(y,s,t),second)
            eq=use(inst(only,b,lb),third)
            take0=rw(ey,lambda t:self.fit(j,w,t,b),ok)
            return rw(eq,lambda t:self.fit(j,w,y,t),take0)
        return wrap_ex(inst(answer,i,li),[u0,s0,z0,b],got)

    def sole(self,k,lc,entries,j,lj,a,la,correct,cap):
        c=self.tape_var
        w=V(6503)
        lw=hyp(LT(w,self.C.codes))
        other=hyp(self.answer(k,c,j,w))
        distinct=hyp(-EQ(w,a))
        diff=prove_by_contra(EQ(a,w),flip(hyp(EQ(a,w))),distinct)
        i,u=vs(6516,2)
        li=hyp(LT(i,self.length))
        off=self.off_pair(j,a,w)
        def unpacked(values,bounds,digit,rank,found):
            y,s,z=values
            point=values,bounds,digit
            ly=bounds[0]
            def appeared(lu,data):
                marked,trial,only=split(data,3)
                first=correct(y,ly,u,lu,marked)
                second=self.contender(k,c,lc,i,li,point,only,j,w,other)
                label=apply(many(cap,(j,lj),(a,la),(w,lw),(y,ly),(u,lu)),diff,first,second)
                return self.transfer_label(k,lc,entries,off,i,li,point,rank,label)
            return get(found,u,appeared)
        one=self.unpack_record(k,c,i,inst(entries,i,li),6518,unpacked)
        slots=intro_all([(i,self.length)],one)
        le,gt=self.reject_all(off,slots)
        same=prove_by_contra(distinct.f,gt,le)
        stats('recover every coefficient column')
        return intro_all([(w,self.C.codes)],intro(other.f,same))

    def long_decode(self,k,lk,tag,record,actual,fixed,cap):
        c=self.tape_var
        j,a=V(6501),V(6522)
        lj=hyp(LT(j,self.cols))
        def given_code(lc,tape):
            entries=proj(tape,1)
            def chosen(la,ref):
                def real(y,ly,u,lu,target):
                    return self.correct(k,lk,tag,j,lj,a,la,ref,fixed,y,ly,u,lu,target)
                yes=self.answer_true(k,c,entries,j,a,real)
                only=self.sole(k,lc,entries,j,lj,a,la,real,cap)
                z=V(6502)
                word=pack(ref,yes,only)
                return give(Bex(z,self.C.codes,W.sub(word.f,a,z)),a,la,word)
            all0=intro_all([(j,self.cols)],get(inst(actual,j,lj),a,chosen))
            return give(self.long_read(k),c,lc,all0)
        return get(record,c,given_code)

    def short_decode(self,o,record):
        c,s,z,u,r,t=vs(6523,6)
        v=V(6494)
        lv=hyp(LT(v,self.C.codes))
        def got(lc,ls,lz,data):
            pair0,found=split(data)
            def got0(lu,info):
                ref,test,unique=split(info,3)
                yes=put(self.single(o,c,u),[(s,ls),(z,lz)],pair(pair0,test))
                other=hyp(self.single(o,c,v))
                def rival(lr,lt,info0):
                    code,trial0=split(info0)
                    es,ez=split_digit(self.posp,r,s,t,z,lt,lz,trans(flip(code),pair0))
                    hit=rw(es,lambda w:self.trial(o,w,t,v),trial0)
                    seen=rw(ez,lambda w:self.trial(o,s,w,v),hit)
                    return use(inst(unique,v,lv),seen)
                eq=wrap_ex(other,[r,t],rival)
                only=intro_all([(v,self.C.codes)],intro(other.f,eq))
                return put(self.short_read(o),[(c,lc),(u,lu)],pack(ref,yes,only))
            return get(found,u,got0)
        return wrap_ex(record,[c,s,z],got)

    def recover(self,packed,actual,fixed,cap):
        i,g,k=vs(6529,3)
        one,two=self.restore()
        short,long=self.collected()
        def got(li,lg,data):
            tag,which=split(data)
            l,r=W.expr[which.f][1:]
            a=self.short_decode(self.short_offset(i,g,False),hyp(l))
            b=self.short_decode(self.short_offset(i,g,True),hyp(r))
            answer=cases(which,ors(a,b.f),ors(b,a.f,False))
            return ors(put(one,[(i,li),(g,lg)],pair(tag,answer)),two)
        def several(lk,data):
            tag,record=split(data)
            decoded=self.long_decode(k,lk,tag,record,actual,fixed,cap)
            return ors(give(two,k,lk,pair(tag,decoded)),one,False)
        return cases(packed,wrap_ex(hyp(short),[i,g],got),get(hyp(long),k,several))


class Columns(Recovery,Selection):
    def __init__(self,C):
        Selection.__init__(self,C)
        self.init_recovery()


def prove(C):
    t=Columns(C)
    packed=hyp(OR(*t.collected()))
    needs=t.constraints()
    proof=t.recover(packed,*needs)
    out=pack(t.raw_family,t.certified_laws,close([],[*needs,packed],proof))
    return close([*t.parameters(),*t.geometry()],[t.two,t.space],out)


if __name__=='__main__':export(prove,*sys.argv[1:])
