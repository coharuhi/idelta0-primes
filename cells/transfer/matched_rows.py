"""Apply the representative lemmas to both orders of one merge window."""
from parent_row import Parent
from child_row import Child
from mask_digit import LowDigit,insert_window,together,reverse
from threshold import test as threshold
from short import *


class Matched:
    def requirements(self):
        own,freq,_,regular=super().requirements()
        return own,freq,self.partition()[1],regular

    def small_children(self,cap):return check(self.partition()[1].f,cap)

    def coloring(self):
        f=self.cells
        return given([f.palette.defined(),f.palette.separation(self.C.factors)])

    def criteria(self):return [*self.coloring(),*super().criteria()]

    def image_base(self):return self.before

    def view(self,post,y,b,t,s):
        row=s if post else add(self.S,s)
        cls=Parent if post else Child
        return cls(self.cells,y,b,t,self.M,row,self.row(row),self.image_base())

    def place_data(self,j,y,t,b):
        return [self.scale(j,t),LT(mul(b,t),self.cells.Q),self.block(j,y,b)]

    def pre_location(self,j,x):
        u,c,d,y,t,b=vs(7907,6)
        Q=self.cells.Q
        ordered=self.windows.ordered(j,add(self.old_index(u,c),d),x,y)
        matches=self.view(False,y,b,t,c).correspondence()
        cell=some([(t,suc(Q)),(b,Q)],conj(*self.place_data(j,y,t,b),matches))
        return every([(u,self.P),(c,self.q),(d,self.q),(y,self.sample.X)],IF(ordered,cell))

    def post_location(self,j,x):
        s,d,y,t,b=vs(7913,5)
        Q=self.cells.Q
        ordered=self.other.ordered(j,add(mul(s,self.q),d),x,y)
        covers=self.view(True,y,b,t,s).cover()
        cell=every([(t,suc(Q)),(b,Q)],chain(*self.place_data(suc(j),y,t,b),covers))
        return every([(s,self.S),(d,self.q),(y,self.sample.X)],IF(ordered,cell))

    def merge_facts(self,j,x):
        own,freq,_,regular=self.requirements()
        view=self.view(False,*vs(7918,4))
        return [own.f,freq.f,regular.f,view.functional(),view.injective(),
                self.pre_location(j,x),self.post_location(j,x)]

    def prepare_matches(self):
        last=self.last_digit
        bits=self.bits
        self.digit_unique=self.sample.bits.separate(self.q,last.r,last.top)
        self.insert_pre=insert_window(self.windows,self.separator)
        bits.use_binary()
        low=LowDigit(last,self.q_power)
        self.read_pre,self.read_post=[low.lemma(w) for w in [self.windows,self.other]]
        y,b,t,s=vs(7918,4)
        args=[y,b,t,s]
        kh=self.inputs[1]
        assert kh.f==LE(self.K,self.C.H)
        small=le_le(D.factor(self.inputs[0],self.K),self.lq)
        row=self.view(False,*args)
        self.child_rule=gens(args,row.transfer_child(self.lm,small))
        stats('match each child row to the canonical representatives')
        row=self.view(True,*args)
        self.parent_rule=gens(args,row.transfer(self.C.factors,kh,self.low,*self.coloring()))
        stats('rank parent hits, separate their colors and fill the parent cell')

    def at_child(self,j,x,fn,inj,loc,u,lu,c,lc,d,ld,y,ly,word,done):
        t,b=vs(7922,2)
        rule=many(loc,(u,lu),(c,lc),(d,ld),(y,ly))
        def placed(lt,lb,info):
            power,valid,block,match=split(info,4)
            pos=parts(power,[0,0])
            rows=law(self.child_rule,y,b,t,c,pos,fn,inj,match)
            return done(t,lt,b,lb,power,valid,block,rows)
        return wrap_ex(use(rule,word),[t,b],placed)

    def child_cap(self,j,lj,x,fn,inj,loc):
        c,v,y=V(4412),V(4413),V(7924)
        lc=hyp(LT(c,self.q))
        final=self.child(c).given(self.M,v)
        pitch=self.windows.pitch
        limit=self.C.adj(P.scale(pitch,weak_lt(lj)),mul(j,pitch),mul(self.J,pitch))
        fit=le_le(D.add_r(limit,self.w),self.headroom)
        index=add(self.old_index(W.Z,c),W.Z)
        found=law(self.insert_pre,j,index,x,fit)
        def chosen(ly,word):
            def bound(t,lt,b,lb,scale,valid,block,rows):
                return proj(take(rows,final),0)
            return self.at_child(j,x,fn,inj,loc,W.Z,self.C.high[3],c,lc,W.Z,self.positive,
                                 y,ly,word,bound)
        result=claim([final],get(found,y,chosen))
        return check(self.partition()[1].f,intro_all([(c,self.q)],result))

    def divide_index(self,a,n,bound,u,d,fn):
        q=self.q
        def divide(_,ld,e):
            low,_=D.under(q,a,self.positive,u,d,ld,e)
            large=hyp(LE(n,u))
            opposite=le_le(D.times_l(self.positive,large),low)
            below=prove_by_contra(large.f,H(pa(12,n,q),bound),opposite)
            eq=trans(e,lift(pa(12,q,u),lambda z:add(z,d)))
            return fn(below,ld,eq)
        return wrap_ex(at(use(at(D.div,q),self.positive),a),[u,d],divide)

    def before_merge(self,j,x,fn,inj,loc):
        a,y=vs(7504,2)
        g,d,u,c,v=vs(7925,5)
        q=self.q
        w=self.windows
        la,ly,word,passed=given([LT(a,self.L),LT(y,self.sample.X),w.ordered(j,a,x,y),w.stage(j,y)])
        def first(lg,ld,e):
            def second(lu,lc,z):
                eq=trans(e,lift(z,lambda k:add(mul(k,q),d)))
                ordered=rw(eq,lambda i:w.ordered(j,i,x,y),word)
                digit=law(self.read_pre,j,x,y,add(mul(u,q),c),d,ordered)
                def cell(t,lt,b,lb,scale,valid,block,rows,stable=None):
                    ok=apply(many(passed,(t,lt),(b,lb),(d,ld)),scale,valid,block,digit)
                    if stable is not None:ok=law(self.stable,x,y,b,t,d,stable,ok)
                    def count(A):
                        test=use(at(proj(take(rows,A),1),d),ok)
                        return put(self.digit_pred(False,a),[(u,lu),(c,lc),(d,ld),(v,A[1])],
                                   pack(eq,A[2],test))
                    return read([(self.child(c),self.M,v)],count)
                return self.at_child(j,x,fn,inj,loc,u,lu,c,lc,d,ld,y,ly,ordered,cell)
            return self.divide_index(g,self.P,lg,u,c,second)
        result=self.divide_index(a,self.S,la,g,d,first)
        law0=intro_all([(a,self.L),(y,self.sample.X)],intros([word.f,passed.f],result))
        return check(self.numerical_test(False,j,x),law0)

    def above_one(self,j,t,scale):
        # If 2^((j+1)r)=1, its logarithm is zero. This forces r=0,
        # whence 2^(Jr)=1, contradicting Q>1.
        book=self.sample.b
        r=self.last_digit.r
        log=mul(suc(j),r)
        def small(eq):
            at_one=rw(flip(eq),lambda z:book.log(z,log),parts(scale,[0,1]))
            zero=book.same_log(W.O,pa(6),log,at_one,W.Z,book.unit)
            le=right(zero,D.factor(at(D.zgt,j),r))
            null=D.anti(le,pa(5,r))
            top=trans(lift(null,lambda z:mul(self.J,z)),pa(9,self.J))
            one=rw(flip(top),lambda i:book.hit(i,W.O),pair(pa(6),book.unit))
            return absurd(one,inst(proj(self.top_cell,1),W.O,self.cells.above),LT(W.O,t))
        return with_le(one_le(parts(scale,[0,0])),lambda p:p,small)

    def after_merge(self,j,x,inj,loc):
        a,y=vs(7504,2)
        s,d,v=vs(7930,3)
        w=self.other
        ly,word,passed=given([LT(y,self.sample.X),w.ordered(j,a,x,y),self.digit_pred(True,a)])
        t,b,e=vs(7703,3)
        lt,lb,le=given([LT(i,n) for i,n in self.cell_args()])
        data=self.place_data(suc(j),y,t,b)
        scale,valid,block,digits=given([*data,self.digits(suc(j),y,e)])
        above=self.above_one(j,t,scale)
        def hit(ls,ld,lv,result):
            eq,graph,test=split(result,3)
            ordered=rw(eq,lambda i:w.ordered(j,i,x,y),word)
            read0=law(self.read_post,j,x,y,s,d,ordered)
            i=V(7088)
            li=hyp(LT(i,self.last_digit.r))
            match=together(reverse(inst(read0,i,li)),inst(digits,i,li))
            same=use(many(self.digit_unique,(d,ld),(e,le)),intro_all([(i,self.last_digit.r)],match))
            moved=rw(same,lambda z:threshold(self.K,v,z),test)
            cells=use(many(loc,(s,ls),(d,ld),(y,ly)),ordered)
            here=apply(many(cells,(t,lt),(b,lb)),scale,valid,block)
            return law(self.parent_rule,y,b,t,s,above,here,inj,v,lv,graph,e,moved)
        result=wrap_ex(passed,[s,d,v],hit)
        ready=intro_all(self.cell_args(),intros([*data,digits.f],result))
        law0=intro_all([(a,self.L),(y,self.sample.X)],intros([word.f,passed.f],ready))
        return check(self.numerical_test(True,j,x),law0)

    def recover_merge(self,j,lj,x,lx,lm,body):
        self.prepare_matches()
        own,freq,regular,fn,inj,pre,post=split(body,7)
        small=D.from_succ(self.M,self.C.below(),lm)
        cap=self.child_cap(j,lj,x,fn,inj,pre)
        first=self.before_merge(j,x,fn,inj,pre)
        last=self.after_merge(j,x,inj,post)
        stats('derive the child cap and both numerical comparisons from membership')
        return [cut(small,p) for p in (own,freq,cap,regular,*self.verified,first,last)]
