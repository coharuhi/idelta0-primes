"""Use the two numerical orders in the merge, deriving all correspondence
between sampled masks and numerical tests from the contents of the window.
"""
from windowed import Windowed, Windows
from placement import Ordered, prepare, together, reverse
from xor_shift import Transfer
from dyadic import Powers
from slices import *


class OrderedMerge(Windowed):
    def make_window(self,post):return Ordered(self.sample,self.L,post)

    def prepare_windows(self):
        s=self.sample
        w,r=self.windows,self.other=[self.make_window(b) for b in (False,True)]
        self.at_start,self.other_start=w.zero(),r.zero()
        self.window_step,self.other_step=Windows.lemma(w,self.stages),Windows.lemma(r,self.stages)
        self.shifts,self.exists_after=prepare([w,r],self.bits)
        self.separator=s.bits.separate(s.X,s.h,s.topX)
        self.bits.use_binary()
        self.prepare_masks()
        self.mask_power=law(Powers(s.b).least(),self.w,self.L,w.top)
        for key in ('pair_masks','by_mask','mask_power'):
            setattr(self.rows0,key,getattr(self,key))
        stats('two mask orders and a single translation for each sample')

    def prepare_masks(self):
        same=Transfer(self.C,self.bits,self.tests,self.L)
        rule=same.lemma()
        self.pair_masks=[same,same]
        self.by_mask=[rule,rule]

    def window(self,post):return self.other if post else self.windows
    def empty_prefix(self,post):return self.other_start if post else self.at_start
    def prefix_move(self,post):return self.other_step if post else self.window_step

    def all_args(self):return [*super().all_args(),self.windows.layout.r]

    def guards(self):
        w=self.windows
        return [*super().guards(),w.top,w.layout.shape,w.layout.small]

    def orders(self,pre,post,u):
        m,r=vs(7502,2)
        low=self.pair_masks[0].points(self.L,m,self.address(pre,u),self.before)
        high=self.pair_masks[1].points(self.L,r,self.after,self.address(post,u))
        return some([(m,self.L),(r,self.L)],AND(low,high))

    def relabel(self,u):return [hyp(self.orders(self.early,self.late,u))]

    def rate(self,u,lu,assumption):
        x,y,v,w=vs(4821,4)
        src,dst=self.address(self.early,u),self.address(self.late,u)
        X=self.tests(src).given(self.L,x)
        Y=self.tests(dst).given(self.L,y)
        m,r=vs(7502,2)
        def ready(*data):
            lm,body=data[-2:]
            *conditions,perm=split(body,7)
            small=D.from_succ(self.M,self.C.below(),lm)
            mid=apply(self.array_bound(),*conditions)
            def compare(post,mask,a,b,point):
                return law(self.by_mask[post],self.L,mask,a,b,pa(15,self.L),self.mask_power,point)
            def shifts(_,__,matches):
                low=compare(False,m,src,self.before,proj(matches,0))
                high=compare(True,r,self.after,dst,proj(matches,1))
                def combine0(A,B):
                    start=P.scale(self.K,take(low,X,A))
                    end=D.add_r(P.scale(self.K,take(high,B,Y)),twice(self.L))
                    return le_le(start,le_le(take(mid,A,B),end))
                return read([(self.digit_count(False),self.L,v),(self.digit_count(True),self.L,w)],combine0)
            return cut(small,wrap_ex(perm,[m,r],shifts))
        return claim([X,Y],wrap_ex(inst(assumption,u,lu),[v for v,_ in self.word_witnesses()],ready))

    def numerical_test(self,post,j,x):
        w=self.window(post)
        a,y=vs(7504,2)
        hit=w.stage(suc(j) if post else j,y)
        rule=IF(self.digit_pred(True,a),hit) if post else IF(hit,self.digit_pred(False,a))
        return every([(a,self.L),(y,self.sample.X)],IF(w.ordered(j,a,x,y),rule))

    def merge_facts(self,j,x):
        return [*[h.f for h in [*self.requirements(),*self.links()]],
                self.numerical_test(False,j,x),self.numerical_test(True,j,x)]

    def recover_merge(self,j,lj,x,lx,lm,body):
        return split(body,8)

    def merges(self):
        j,u,x=vs(7506,3)
        s=self.sample
        sample=self.stages.grid(self.T0,W.Z,'plain')
        body=conj(sample.generated(u,x,False),*self.merge_facts(j,x))
        row=some([(x,s.X),(self.C.offset,self.C.X),(self.M,suc(self.C.below()))],body)
        return hyp(every([(j,self.J),(u,self.P)],row))

    def same_sample(self,x,lx,z,lz,old,new):
        i=V(7088)
        s=self.sample
        li=hyp(LT(i,s.h))
        eq=together(inst(old,i,li),reverse(inst(new,i,li)))
        return use(many(self.separator,(x,lx),(z,lz)),intro_all([(i,s.h)],eq))

    def numerical_points(self,j,lj,u,lu,x,lx,generated,post,mask,shift,link):
        """For the old test a hit supplies its placed word. For the new
        test first construct a placed word, then use the parent implication.
        """
        s=self.sample
        w=self.window(post)
        left,right=vs(7226,2)
        a,b=(right,left) if post else (left,right)
        la,lb=given([LT(a,self.L),LT(b,self.L)])
        pair0=self.bits.xor(self.L,mask,left,right)
        move=use(many(shift,(a,la),(b,lb)),hyp(pair0))
        slot=self.slot(j,self.w,post)
        row=probe(self.C,self.address(slot,u),a)
        f=self.test_key(slot,a)
        stage=suc(j) if post else j
        bound=lj if post else lt_trans(lj,next_gt(self.J))
        test,table=self.expose(j,self.w,a,post,bound,next_gt(self.w),la)
        actual=inst(table,u,lu)
        view=inst(test,x,lx)
        y,z=vs(7510,2)
        def ordered(ly,placed):
            placement=use(inst(move,y,ly),placed)
            return use(many(link,(b,lb),(y,ly)),placement)
        if post:
            start=self.digit_pred(True,b)
            def got(ly,placed):
                yes=use(ordered(ly,placed),hyp(start))
                ask=give(w.ask(j,stage,self.w,a,x),y,ly,pair(placed,yes))
                accept=use(proj(view,1),ask)
                code=self.stages.test(self.T0,f,W.Z,u,'plain')
                sample=give(code,x,lx,pair(generated,accept))
                return use(proj(actual,1),sample)
            result=get(at(self.exists_after,j,a,x),y,got)
        else:
            start=row
            def got(lz,data):
                other,hit=split(data)
                eq=self.same_sample(z,lz,x,lx,other,generated)
                accept=rw(eq,lambda v:s.accepts(f,v),hit)
                ask=use(proj(view,0),accept)
                def accepted(ly,word):
                    placed,yes=split(word)
                    return use(ordered(ly,placed),yes)
                return get(ask,y,accepted)
            result=get(use(proj(actual,0),hyp(start)),z,got)
        return intro_all([(left,self.L),(right,self.L)],intros([pair0,start],result))

    def get_board(self,j,lj,u,lu,emit):
        x,offset,M=V(7508),self.C.offset,self.M
        def ready(lx,lo,lm,body):
            word,rest=split(body)
            facts=self.recover_merge(j,lj,x,lx,lm,rest)
            return emit(x,lx,word,[(offset,lo),(M,lm)],facts)
        old=many(self.merges(),(j,lj),(u,lu))
        return wrap_ex(old,[x,offset,M],ready)

    def reorder(self):
        j,u=V(4905),V(4820)
        m,r=vs(7502,2)
        lj,lu=given([LT(j,self.J),LT(u,self.P)])
        pitch=self.windows.pitch
        limit=self.C.adj(P.scale(pitch,weak_lt(lj)),mul(j,pitch),mul(self.J,pitch))
        fit=le_le(D.add_r(limit,self.w),self.headroom)
        pre,post=self.slot(j,self.w),self.slot(j,self.w,True)
        orders=self.orders(pre,post,u)
        core=conj(*[f.f for f in [*self.requirements(),*self.links()]],orders)
        target=some(self.word_witnesses(),core)
        def emit(x,lx,word,witnesses,facts):
            *conditions,first,last=facts
            low,high=[law(rule,j,x,fit) for rule in self.shifts]
            def before(bm,shift):
                lower=self.numerical_points(j,lj,u,lu,x,lx,word,False,m,shift,first)
                def after(br,shift2):
                    upper=self.numerical_points(j,lj,u,lu,x,lx,word,True,r,shift2,last)
                    return put(orders,[(m,bm),(r,br)],pair(lower,upper))
                return get(high,r,after)
            data=pack(*conditions,get(low,m,before))
            return put(target,witnesses,data)
        result=self.get_board(j,lj,u,lu,emit)
        return intro_all([(j,self.J),(u,self.P)],result)

    def merge_inputs(self):return [self.merges()]

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.rows0.assumptions()[3])
        return [*facts,*self.merge_inputs()]

    def complete(self,proof):
        proof=super().complete(proof)
        link=check(self.rows0.assumptions()[3].f,self.reorder())
        stats('replace both comparisons of mask orders by explicit XOR translations')
        return cut(link,proof)


def prove(C):
    t=OrderedMerge(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
