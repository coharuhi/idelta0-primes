"""Take the changes of test from a mask prefix in an H-bit window.
Either a tick leaves the sampled test alone or it toggles exactly one bit.
"""
from joined import Joined
from windows import Windows, iff, selected, negated, together, reverse, within
from slices import *


class Windowed(Joined):
    def prepare_records(self):
        super().prepare_records()
        s=self.sample
        self.prepare_windows()
        w=self.window(False)
        self.headroom=hyp(LE(add(mul(self.J,w.pitch),self.w),s.h))
        self.capacity0=hyp(LE(mul(twice(suc(self.J)),suc(self.w)),self.p))
        self.first_stage=hyp(Ball(V(7450),s.X,w.stage(W.Z,V(7450))))
        self.views=given([self.description(False),self.description(True)])

    def prepare_windows(self):
        w=self.windows=Windows(self.sample,self.L)
        self.at_start=w.zero()
        self.window_step=w.lemma(self.stages)

    def window(self,post):return self.windows
    def prefix_move(self,post):return self.window_step
    def empty_prefix(self,post):return self.at_start

    def all_args(self):
        return [*super().all_args(),self.windows.pitch,self.windows.base]

    def guards(self):
        return [*super().guards(),self.headroom,self.capacity0]

    def direct_step(self,l,r,a):
        u=V(7451)
        return Ball(u,self.P,IF(probe(self.C,self.address(l,u),a),probe(self.C,self.address(r,u),a)))

    def data(self,l,r,a):
        return OR(self.direct_step(l,r,a),Freed.data(self,l,r,a))

    def compare_tests(self,l,r,a):
        return OR(self.direct_step(l,r,a),super().compare_tests(l,r,a))

    def through_change(self,l,r,a,rule):
        plain=self.direct_step(l,r,a)
        shifted=Freed.data(self.rows0,l,r,a)
        known=super().through_change(l,r,a,hyp(W.expr[rule.f][2]))
        return cases(rule,ors(hyp(plain),shifted),ors(known,plain,False))

    def tick(self,paired,no):
        l,r,a,x,y=vs(6074,5)
        core=super().tick(paired,no)
        condition=hyp(self.data(l,r,a))
        old=hyp(Freed.data(self,l,r,a))
        hard=use(at(core,l,r,a),old)
        easy=hyp(self.direct_step(l,r,a))
        points=compare_rows(self.C,self.P,self.bit_column(l,a),self.bit_column(r,a),easy)
        X=self.col(l,a).given(self.P,x)
        Y=self.col(r,a).given(self.P,y)
        le=le_le(take(points,X,Y),D.in_sum(y,self.E))
        return close([l,r,a],[condition],cases(condition,claim([X,Y],le),hard))

    def test_key(self,slot,a):return add(mul(self.L,slot),a)

    def room_for_slot(self,j,t,post,lj,lt):
        """The signed stage, the prefix length and the mask fit below p^4."""
        C=self.C
        lim=suc(self.J)
        below=lt_trans(lj,next_gt(self.J)) if post else lj
        sign=suc(twice(j)) if post else twice(j)
        large=C.adj(plus_bounds(lt0(below),lt0(below)),suc(suc(twice(j))),twice(lim))
        both=lt_le(next_gt(suc(twice(j))),large)
        small=both if post else lt_trans(next_gt(twice(j)),both)
        word=within(at(D.zgt,self.w),small,lt)
        eq=lift(pa(12,suc(self.w),sign),lambda v:add(v,t))
        whole=H(pa(12,suc(self.w),twice(lim)),L(eq,word))
        return lt_le(whole,self.capacity0)

    def room_for_key(self,j,t,a,post,lj,lt,la):
        C=self.C
        slot=self.room_for_slot(j,t,post,lj,lt)
        key=within(self.lpos,slot,la)
        limit=C.adj(P.scale(self.p,self.ll),mul(self.L,self.p),self.sample.L)
        return lt_le(key,limit)

    def description(self,post):
        j,t,a,z,u=vs(7452,5)
        s,w=self.sample,self.window(post)
        stage=suc(j) if post else j
        slot=self.slot(j,t,post)
        f=self.test_key(slot,a)
        menu=Ball(z,s.X,iff(s.accepts(f,z),w.ask(j,stage,t,a,z)))
        sampled=self.stages.test(self.T0,f,W.Z,u,'plain')
        table=Ball(u,self.P,iff(probe(self.C,self.address(slot,u),a),sampled))
        args=[(j,self.J if post else suc(self.J)),(t,suc(self.w)),(a,self.L)]
        return every(args,AND(menu,table))

    def expose(self,j,t,a,post,lj,lt,la):
        return split(many(self.views[int(post)],(j,lj),(t,lt),(a,la)))

    def pass_test(self,f,g,u,point):
        """Move a pointwise test implication through the generator graph."""
        s=self.sample
        v=self.stages.grid(self.T0,W.Z,'plain')
        z=V(7104)
        src,dst=v.direct_test(f,u,False),v.direct_test(g,u,False)
        def inside(lz,proof):
            word,hit=split(proof)
            yes=use(inst(point,z,lz),hit)
            return give(dst,z,lz,pair(word,yes))
        return intro(src,get(hyp(src),z,inside))

    def symmetric(self,i,z,v,relation):
        j=V(1915)
        s=self.sample
        here=EQ(i,j)
        val=s.bits.bit(s.X,z,j)
        next0=s.bits.bit(s.X,v,j)
        at_j=inst(relation,j,hyp(LT(j,s.h)))
        def move(branch):
            same=together(at_j,selected(here,-val,val,branch))
            old=reverse(negated(same) if branch.f==here else same)
            return together(old,reverse(selected(here,-next0,next0,branch)))
        return intro_all([(j,s.h)],decide(here,move,move))

    def chain_at(self,arrow,*later):
        start=-W.expr[arrow.f][1]
        point=use(arrow,hyp(start))
        for rule in later:point=use(rule,point)
        return intro(start,point)

    def derive_tick(self,post):
        j,t,a=vs(6057,3)
        w,s=self.window(post),self.sample
        lim=self.J if post else suc(self.J)
        lj,lt,la=given([LT(j,lim),LT(t,self.w),LT(a,self.L)])
        k=suc(j) if post else j
        l,r=self.slot(j,t,post),self.slot(j,suc(t),post)
        entry0=lt_trans(lt,next_gt(self.w))
        entry1=add_lt(lt,W.O)
        low,before=self.expose(j,t,a,post,lj,entry0,la)
        high,after=self.expose(j,suc(t),a,post,lj,entry1,la)
        f0=self.test_key(l,a)
        f1=self.test_key(r,a)
        source,target=(r,l) if post else (l,r)
        f,g=(f1,f0) if post else (f0,f1)
        initial,final=(after,before) if post else (before,after)
        plain=self.direct_step(source,target,a)
        shifted=Joined.compare_tests(self,source,target,a)
        def same(off):
            z,u=V(7457),V(7451)
            lz,lu=given([LT(z,s.X),LT(u,self.P)])
            raw=use(proj(at(self.prefix_move(post),j,k,t,a,z),0),off)
            eq=together(together(inst(low,z,lz),raw),reverse(inst(high,z,lz)))
            each=intro_all([(z,s.X)],proj(eq,int(post)))
            passed=self.pass_test(f,g,u,each)
            first=proj(inst(initial,u,lu),0)
            last=proj(inst(final,u,lu),1)
            rule=intro_all([(u,self.P)],self.chain_at(first,passed,last))
            return ors(check(plain,rule),shifted)
        def change(on):
            z,v=vs(7409,2)
            lz,lv=given([LT(z,s.X),LT(v,s.X)])
            i=w.at(j,t)
            cond=hyp(self.stages.toggle_word(i,z,v))
            if post:
                first=proj(inst(high,z,lz),0)
                second=proj(inst(low,v,lv),1)
                rule=use(proj(at(self.prefix_move(post),j,k,t,a,v),1),on)
                arrow=proj(law(rule,z,self.symmetric(i,z,v,cond)),1)
            else:
                first=proj(inst(low,z,lz),0)
                second=proj(inst(high,v,lv),1)
                rule=use(proj(at(self.prefix_move(post),j,k,t,a,z),1),on)
                arrow=proj(law(rule,v,cond),0)
            link=intro_all([(z,s.X),(v,s.X)],intro(cond.f,self.chain_at(first,arrow,second)))
            u=V(7429)
            lu=hyp(LT(u,self.P))
            sampled=pair(proj(inst(initial,u,lu),0),proj(inst(final,u,lu),1))
            data=pair(link,intro_all([(u,self.P)],sampled))
            le=weak_lt(lj) if post else D.from_succ(j,self.J,lj)
            limit=self.C.adj(P.scale(w.pitch,le),mul(j,w.pitch),mul(self.J,w.pitch))
            fit=le_le(D.add_r(limit,self.w),self.headroom)
            li=lt_le(D.add_l(mul(j,w.pitch),lt),fit)
            lf=self.room_for_key(j,t,a,post,lj,entry0,la)
            lg=self.room_for_key(j,suc(t),a,post,lj,entry1,la)
            bounds=[(i,li),(f,lg if post else lf),(g,lf if post else lg)]
            return ors(put(shifted,bounds,data),plain,False)
        trial=decide(w.selected(a,t),change,same)
        result=intro_all([(j,lim),(t,self.w),(a,self.L)],trial)
        return check(self.ticks[int(post)].f,result)

    def start_hits(self):
        s=self.sample
        u=V(4906)
        lu=hyp(LT(u,self.P))
        zero=W.Z
        first=at(D.zgt,self.J)
        bits=at(D.zgt,self.w)
        tests,table=self.expose(zero,zero,zero,False,first,bits,self.lpos)
        key=self.test_key(self.start(zero),zero)
        grid=self.stages.grid(self.T0,zero,'plain')
        generated=s.encode(s.X,s.h,s.topX,s.bits.separate(s.X,s.h,s.topX),
                           lambda j:grid.direct(j,u),*vs(7458,4))
        z=V(7462)
        def at_word(lz,proof):
            yes=inst(self.first_stage,z,lz)
            actual=law(self.at_start,zero,zero,zero,z,lz)
            hit=use(proj(inst(tests,z,lz),1),use(proj(actual,1),yes))
            code=give(grid.direct_test(key,u,False),z,lz,pair(proj(proof,0),hit))
            return use(proj(inst(table,u,lu),1),code)
        return intro_all([(u,self.P)],get(generated,z,at_word))

    def at_empty(self,post):
        s=self.sample
        j,u,a=vs(4905,3)
        limit=self.J if post else suc(self.J)
        lj,lu,la=given([LT(j,limit),LT(u,self.P),LT(a,self.L)])
        k=suc(j) if post else j
        lk=add_lt(lj,W.O) if post else lj
        lt=at(D.zgt,self.w)
        zero=W.Z
        mask,table=self.expose(j,zero,a,post,lj,lt,la)
        raw,canon=self.expose(k,zero,zero,False,lk,lt,self.lpos)
        f=self.test_key(self.slot(j,zero,post),a)
        g=self.test_key(self.start(k),zero)
        z=V(7463)
        lz=hyp(LT(z,s.X))
        law1=together(inst(mask,z,lz),law(self.empty_prefix(post),j,k,a,z,lz))
        law2=together(inst(raw,z,lz),law(self.at_start,k,k,zero,z,lz))
        eq=together(law1,reverse(law2))
        guard=intro_all([(z,s.X)],proj(eq,0 if post else 1))
        src,dst=(table,canon) if post else (canon,table)
        point=self.pass_test(f if post else g,g if post else f,u,guard)
        condition=self.chain_at(proj(inst(src,u,lu),0),point,proj(inst(dst,u,lu),1))
        return intro_all([(j,limit),(a,self.L),(u,self.P)],condition)

    def criteria(self):
        facts=super().criteria()
        for rule in [*self.ticks,*self.rows0.assumptions()[:3]]:facts.remove(rule)
        return [*facts,self.first_stage,*self.views]

    def complete(self,proof):
        proof=super().complete(proof)
        for side in (False,True):proof=cut(self.derive_tick(side),proof)
        start=self.rows0.assumptions()[:3]
        for p,q in zip(start,[self.start_hits(),self.at_empty(False),self.at_empty(True)]):
            proof=cut(check(p.f,q),proof)
        stats('initial stage, empty masks and single-bit changes')
        return proof


def prove(C):
    t=Windowed(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
