"""Join the final short list to the long comparisons at one-bit changes."""
from lists import Lists
from row_shift import Stored, Embedding, masked, index, within, iff
from slices import *


class Joined(Lists):
    sample_class=Stored
    sample_model=Embedding

    def prepare_assignment(self,s):
        self.origin=V(7420)
        self.alt=V(7426)
        self.extent=add(self.origin,twice(mul(s.L,s.h)))
        tables=super().prepare_assignment(s)
        self.embedded=self.stages.lemma()
        self.change_test=self.stages.flip_back()
        stats('common short shift for every sample and test')
        return tables

    def prepare_records(self):
        super().prepare_records()
        self.grid_room=hyp(LE(mul(self.P,self.extent),self.C.codes))
        self.grid_rows=hyp(self.long_values())
        self.ticks=given([self.changes(False),self.changes(True)])

    def all_args(self):
        names=super().all_args()
        names.remove(self.rows0.long_mark)
        return [*names,self.origin]

    def guards(self):
        return [*super().guards(),self.grid_room]

    def column_pair(self,i,f):
        return add(self.origin,twice(self.stages.key(i,f)))

    def long(self,k):
        if self.long_mark!=V(6811):return LT(k,self.cap)
        s=self.sample
        A=vs(7421,3)
        f,u=vs(7424,2)
        args=[*[(v,s.d) for v in A],(f,s.L),(u,s.P)]
        i=index(A,s.d)
        item=self.address(self.column_pair(i,f),u)
        return some(args,AND(LT(i,s.h),EQ(item,k)))

    def long_values(self):
        s=self.sample
        v=masked(s)
        x=V(7427)
        c=self.column_pair(s.i,s.f)
        k=self.address(c,s.seed)
        def row(b):
            hit=probe(self.C,add(k,s.P) if b else k,x)
            return iff(hit,v.direct_test(s.f,x,b))
        args=[*[(a,s.d) for a in s.A],(s.f,s.L),(s.seed,s.P),(x,s.U)]
        return every(args,IF(s.inside.f,AND(row(False),row(True))))

    def raw_rows(self,ls,lf,lu,x,lx,inside):
        s=self.sample
        local=many(self.grid_rows,*zip(s.A,ls),(s.f,lf),(s.seed,lu),(x,lx))
        return split(use(local,inside))

    def reconstruct(self):
        """Derive the long records from the fixed grid table."""
        s=self.sample
        k,U=self.tag,self.C.codes
        args=self.record_args()[1:]
        mark=hyp(self.rows0.long(k))
        target=some(args,AND(s.inside.f,self.grid_hits.f))
        def unpack(l0,l1,l2,lf,lu,data):
            inside,eq=split(data)
            x=V(7300)
            bounds=[l0,l1,l2]
            first,last=self.raw_rows(bounds,lf,lu,x,hyp(LT(x,self.D)),inside)
            raw=intro_all([(x,self.D)],pair(proj(first,0),proj(last,1)))
            g=self.address(self.column_pair(s.i,s.f),s.seed)
            before=ors(raw,W.expr[self.grid_comparison(g)][2])
            fixed=rw(eq,self.grid_comparison,before)
            lp=le_le(D.factor(self.C.high[3],self.P),
                     right(pa(12,self.stages.Y,s.L),D.factor(self.stages.pY,s.L)))
            room=lt_le(lu,le_le(lp,self.small_keys))
            record=[(s.seed,room),*zip(s.A,bounds),(s.f,lf)]
            return put(target,record,pair(inside,fixed))
        facts=wrap_ex(mark,[*s.A,s.f,s.seed],unpack)
        return check(self.raw_material.f,intro_all([(k,U)],intro(mark.f,facts)))

    def compare_tests(self,l,r,a):
        """A pair of cell tests changes one bit. Only the two
        directed links to the sampled, unshifted tests are needed."""
        s,t=self.sample,self.stages
        f,g=s.f,self.alt
        j,u=vs(7428,2)
        link=t.matches(j,f,g)
        def ordinary(h):return t.test(t.T,h,W.Z,u,'plain')
        first=IF(probe(self.C,self.address(l,u),a),ordinary(f))
        last=IF(ordinary(g),probe(self.C,self.address(r,u),a))
        samples=Ball(u,self.P,AND(first,last))
        return some([(j,s.h),(f,s.L),(g,s.L)],AND(link,samples))

    def changes(self,post):
        j,t,a=vs(6057,3)
        l,r=self.slot(j,t,post),self.slot(j,suc(t),post)
        if post:l,r=r,l
        args=[(j,self.J if post else suc(self.J)),(t,self.w),(a,self.L)]
        return every(args,self.compare_tests(l,r,a))

    def mark_column(self,bounds,inside,lf):
        s=self.sample
        c=self.column_pair(s.i,s.f)
        lc=within(self.C.high[4],inside,lf)
        # Double both endpoints of the key inequality.
        small=D.add_l(self.origin,twice_lt(lc))
        room=le_le(D.factor(self.C.high[3],self.extent),self.grid_room)
        u=V(6055)
        lu=hyp(LT(u,self.P))
        k=self.address(c,u)
        level=within(self.C.high[3],small,lu)
        low=L(lift(pa(12,self.P,c),lambda a:add(a,u)),level)
        yes=put(self.rows0.long(k),[*zip(s.A,bounds),(s.f,lf),(u,lu)],pair(inside,refl(k)))
        return lt_le(small,room),intro_all([(u,self.P)],pair(lt_le(low,self.grid_room),yes))

    def top_tail(self,y,z):
        t=self.stages
        a=V(7360)
        small=hyp(LT(a,t.T))
        eq=iff(t.bit(y,a),t.bit(z,a))
        step=intro(LE(t.T,a),absurd(small,hyp(LE(t.T,a)),eq))
        return intro_all([(a,t.T)],step)

    def make_links(self,l,r,a,bounds,inside,lf,lg,link,points,post):
        s,t=self.sample,self.stages
        c=self.column_pair(s.i,s.f)
        u,omega=V(6052),V(6056)
        targets=((suc(c),omega),(r,a)) if post else ((l,a),(c,omega))
        dest=self.rows0.links_to_pair(*targets,omega)
        lo,lu=given([LT(omega,self.D),LT(u,self.P)])
        embedded=at(self.embedded,omega)
        for condition in bounds:embedded=cut(condition,embedded)
        y=V(7407)
        def got(ly,valid):
            h,lh=(self.alt,lg) if post else (s.f,lf)
            shift1,shift2=(y,W.Z) if post else (W.Z,y)
            l1,l2=(ly,t.pY) if post else (t.pY,ly)
            g=self.pair_base(t.T,shift1,shift2,h)
            lg0=self.address_in(t.T,shift1,shift2,h,next_gt(t.T),l1,l2,lh)
            source=self.rows0.seen(t.T,g)
            seen=put(source,[(shift1,l1),(shift2,l2),(h,lh)],pair(refl(g),self.top_tail(shift1,shift2)))
            short1,short2,*_=self.values(t.T,next_gt(t.T),g,shift1,l1,shift2,l2,h,lh,refl(g),u,lu)
            transfer=many(valid,(u,lu),(h,lh))
            low,high=split(inst(points,u,lu))
            long1,long2=self.raw_rows(bounds,lf,hyp(LT(s.seed,self.P)),omega,lo,inside)
            def value(proof):return use(at(gen(s.seed,intro(LT(s.seed,self.P),proof)),u),lu)
            def combine(first,second):
                hit=-W.expr[first.f][1]
                return intro(hit,use(second,use(first,hyp(hit))))
            if not post:
                first=combine(low,proj(short1,1))
                second=combine(proj(short2,0),combine(proj(transfer,0),proj(value(long1),1)))
            else:
                eq=self.C.norm(add(self.address(c,u),self.P),self.address(suc(c),u))
                origin=probe(self.C,self.address(suc(c),u),omega)
                known=rw(flip(eq),lambda k:probe(self.C,k,omega),hyp(origin))
                tested=use(proj(value(long2),0),known)
                other=law(self.change_test,s.f,self.alt,u,omega,link,tested)
                converted=use(proj(transfer,1),other)
                first=intro(origin,use(proj(short1,1),converted))
                second=combine(proj(short2,0),high)
            data=pack(seen,intro_all([(u,self.P)],first),intro_all([(u,self.P)],second))
            return give(W.expr[-W.expr[-dest][2]][2],g,lg0,data)
        return check(dest,intro_all([(omega,self.D)],get(embedded,y,got)))

    def through_change(self,l,r,a,rule):
        s=self.sample
        i=V(7428)
        def ready(li,lf,lg,data):
            changed,points=split(data)
            triple=law(s.rows,i,lt_le(li,s.height))
            def at_row(l0,l1,l2,eq):
                bounds=[l0,l1,l2]
                inside=L(eq,li)
                link=rw(eq,lambda x:self.stages.matches(x,s.f,self.alt),changed)
                lc,marked=self.mark_column(bounds,inside,lf)
                def do(side):return self.make_links(l,r,a,bounds,inside,lf,lg,link,points,side)
                c=self.column_pair(s.i,s.f)
                return give(Freed.data(self.rows0,l,r,a),c,lc,pack(marked,do(False),do(True)))
            return wrap_ex(triple,s.A,at_row)
        return wrap_ex(rule,[i,s.f,self.alt],ready)

    def build_bridge(self,post):
        j,t,a=vs(6057,3)
        limit=self.J if post else suc(self.J)
        l,r=self.slot(j,t,post),self.slot(j,suc(t),post)
        if post:l,r=r,l
        lj,lt,la=given([LT(j,limit),LT(t,self.w),LT(a,self.L)])
        rule=many(self.ticks[int(post)],(j,lj),(t,lt),(a,la))
        out=self.through_change(l,r,a,rule)
        fixed=intro_all([(j,limit),(t,self.w),(a,self.L)],out)
        return check(self.rows0.bridges()[int(post)].f,fixed)

    def criteria(self):
        facts=super().criteria()
        for rule in [self.raw_material,*self.rows0.bridges()]:facts.remove(rule)
        return [*facts,self.grid_rows,*self.ticks]

    def complete(self,proof):
        proof=cut(self.reconstruct(),proof)
        for post in (False,True):proof=cut(self.build_bridge(post),proof)
        stats('derive both final-list comparisons from a one-bit test change')
        return cut(self.C.hp,proof)


def prove(C):
    t=Joined(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
