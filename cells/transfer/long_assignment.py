"""Construct the long assignment before making any short stage choices.

In the auxiliary reader both short orders return a constant. Every long
address excludes those orders, even for an arbitrary (unbounded) key.
"""
from copy import copy
from types import SimpleNamespace
from catalog import tape_of
from query_cell import QueryCell
from field_columns import four0
from formula_transfer import transfer
from book import first_unique
from short import *
from short import P as arithmetic


class LongAssignment:
    def sample_model(self,s):
        stages=super().sample_model(s)
        self.make_clean(s)
        s.beta=self.long_bit
        s.public=hyp(s.public_scores())
        s.operational=hyp(s.comparison(s.g))
        return stages

    def make_clean(self,s):
        # The public tests already have their final interpretation. There
        # is no reference bit or short-stage bit in a long signed query.
        # Both the stage count and the score threshold are free inside
        # the new query. Reserve fresh eigenvariables in the frame copy.
        self.C.frame_renaming={6000:3970,6001:3971}
        clean=self.clean=copy(self)
        C=clean.C=copy(self.C)
        C.codes=s.C.codes
        p,P=s.p,s.P
        clean.p,clean.P,clean.n=p,P,twice(P)
        clean.start0,clean.stride,clean.T0=s.start0,s.stride,s.T0
        clean.r,clean.err=V(6302),V(6001)
        clean.cols=V(6480)
        clean.length=suc(clean.r)
        clean.tape=tape_of(C)
        v=self.roots_type.vector_type(s.b,s.bits,clean.cols,four0(V(8163)),V(6551),C.codes,p)
        C.factors=SimpleNamespace(vec=v)
        clean.big=self.writer_type(clean)
        q=QueryCell(C,s.start0,s.stride,C.codes,s.T0,p,None,None,None)
        def signed(k,a,b,t,post):
            if k!=2:return LT(W.Z,W.Z)
            hit=s.ask(a,add(mul(b,P),t),post)
            return hit if post else -hit
        o,a=V(6100),V(6200)
        def query(t):return q.read(o,t,signed)
        length=C.adj(arithmetic.scale(P,hyp(LE(twice(W.O),p))),clean.n,C.below())
        indicator=Indicator(C,lambda t:v.score(query,a,t))
        rows=C.sum('long reader without short rows',[a],length,indicator,2)
        clean.read_score=C.family(gen(o,rows))
        y,t,u=vs(3230,3)
        table=clean.slice_code(y,u)
        assert not W.masks[abs(table)] & (W.masks[V(7101)]|W.masks[V(7351)])
        self.seed_data=table,v.prediction(u,t)
        stats('construct an assignment-independent long slice table')

    @cache
    def long_bit(self,x):
        y,t,u=vs(3230,3)
        s=self.sample
        data=conj(EQ(x,add(mul(y,s.P),t)),*self.seed_data)
        return some([(y,s.p),(t,s.P),(u,s.C.codes)],data)

    def transfer_slice(self,y,u):
        src=self.slice_code(y,u)
        dest=self.clean.slice_code(y,u)
        def blank(a,b):
            if a<0 or W.expr[a][:2]!=('E',V(3204)):return
            q=self.menu
            i,h,t=vs(3233,3)
            def got(li,lh,lt,info):
                eq=proj(info,0)
                offset,other=D.data(eq)
                assert check(LT(i,self.T0),li)
                k,z=V(6563),V(6496)
                assert offset==self.long_offset(k,z)
                post=other==self.short_offset(i,h,True)
                assert other==self.short_offset(i,h,post)
                below=q.below(i,li,q.region(i,h,post,lh))
                return absurd(L(flip(eq),below),q.long(k,self.p,z),b)
            return wrap_ex(hyp(a),[i,h,t],got)
        return transfer(src,dest,blank)

    def fixed_long(self):
        y,u,t=vs(3219,3)
        v=self.C.factors.vec
        ly,lu,lt,chosen=given([LT(y,self.p),LT(u,v.U),LT(t,self.P),self.slice_code(y,u)])
        clean=cut(chosen,self.transfer_slice(y,u))
        x=add(mul(y,self.P),t)
        bit=self.long_bit(x)
        pred=v.prediction(u,t)
        yes=put(bit,[(y,ly),(t,lt),(u,lu)],pack(refl(x),clean,hyp(pred)))
        z,r,w=vs(3236,3)
        def got(lz,lr,lw,data):
            eq,code,hit=split(data,3)
            pos=self.C.high[3]
            same,tail=self.menu.divide_key(self.P,y,t,z,r,lt,lr,eq,pos)
            also=rw(flip(same),lambda k:self.clean.slice_code(k,w),code)
            unique=first_unique(w,u,also,clean)
            here=rw(unique,lambda a:v.prediction(a,r),hit)
            return rw(flip(tail),lambda b:v.prediction(u,b),here)
        no=wrap_ex(hyp(bit),[z,r,w],got)
        exact=pair(intro(bit,no),intro(pred,yes))
        out=intro(chosen.f,intro_all([(t,self.P)],exact))
        return check(self.beta_laws()[1].f,intro_all([(y,self.p),(u,v.U)],out))

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.beta_laws()[1])
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        answer=cut(self.fixed_long(),proof)
        stats('derive the long bit equation at every packed slice')
        return answer



