"""Arithmetic addresses for the paired short lists and public short tests."""
from seeded import Seeded
from sample_steps import Samples, within
from slices import *


class Lists(Seeded):
    sample_model=Samples

    def prepare_assignment(self,s):
        self.stages=t=self.sample_model(s)
        self.list_origin=V(7380)
        self.four=twice(twice(W.O))
        self.pos4=twice_pos(at(D.zgt,W.O))
        self.list_length=mul(t.L,mul(t.Y,mul(t.Y,suc(t.T))))
        self.initial=t.initial()
        self.pairing=t.pair_inputs()
        self.choose_short=t.select(hyp(LT(W.Z,s.h)))
        stats('two prior pairs and one short key per side')
        return super().prepare_assignment(s)

    def prepare_records(self):
        super().prepare_records()
        t=self.stages
        U=self.C.codes
        self.list_room=hyp(LE(add(self.list_origin,mul(self.four,self.list_length)),U))
        self.small_keys=hyp(LE(t.M,U))
        self.short_room=hyp(LE(mul(self.P,twice(t.M)),self.little.N))
        self.list_data=hyp(self.tables())
        self.public_short=hyp(self.scores())

    def all_args(self):
        names=super().all_args()
        names.remove(self.mark)
        names.remove(self.rows0.mark)
        return [*names,self.stages.Y,self.stages.rule,self.list_origin]

    def guards(self):
        t=self.stages
        return [*super().guards(),t.top,t.width,self.list_room,self.small_keys,self.short_room]

    def pair_base(self,i,y,z,f):
        t=self.stages
        data=add(mul(t.Y,add(mul(t.Y,i),y)),z)
        return add(self.list_origin,mul(self.four,t.key(data,f)))

    def seen(self,i,g):
        t=self.stages
        if self.mark!=V(6810):return LT(g,t.M)
        y,z,f=vs(7381,3)
        ok=AND(EQ(self.pair_base(i,y,z,f),g),t.tail(i,y,z))
        return some([(y,t.Y),(z,t.Y),(f,t.L)],ok)

    def address_in(self,i,y,z,f,li,ly,lz,lf):
        t=self.stages
        data=within(t.pY,within(t.pY,li,ly),lz)
        room=within(t.posL,data,lf)
        low=within(self.pos4,room,self.pos4)
        _,u,_=W.expr[D.data(low)[0]]
        bound=lt_le(D.add_l(self.list_origin,L(pa(1,u),low)),self.list_room)
        return check(LT(self.pair_base(i,y,z,f),self.C.codes),bound)

    def tables(self):
        t=self.stages
        i,y,z,f,u=vs(7384,5)
        g=self.pair_base(i,y,z,f)
        two=twice(W.O)
        def entry(base,shift,extra):
            loc=add(base,two) if extra else base
            return AND(IF(R(loc,u),t.test(i,f,shift,u,'last' if extra else 'plain')),
                       IF(t.test(i,f,shift,u,'last' if extra else 'plain'),R(loc,u)))
        entries=conj(entry(g,y,False),entry(suc(g),z,False),entry(g,y,True),entry(suc(g),z,True))
        return every([(i,suc(t.T)),(y,t.Y),(z,t.Y),(f,t.L),(u,self.P)],entries)

    def values(self,i,li,g,y,ly,z,lz,f,lf,eq,u,lu):
        facts=many(self.list_data,(i,li),(y,ly),(z,lz),(f,lf),(u,lu))
        two=twice(W.O)
        def adjust(entry,second,extra):
            def hit(k):
                base=suc(k) if second else k
                return R(add(base,two) if extra else base,u)
            x,y=split(entry)
            truth=W.expr[x.f][2]
            return rw(eq,lambda k:AND(IF(hit(k),truth),IF(truth,hit(k))),entry)
        return [adjust(entry,bool(j%2),j>=2) for j,entry in enumerate(split(facts,4))]

    def get_pair(self,i,g,record,fn):
        y,z,f=vs(7392,3)
        def one(ly,lz,lf,data):
            eq,tail=split(data)
            return fn(y,ly,z,lz,f,lf,eq,tail)
        return wrap_ex(record,[y,z,f],one)

    def bottom(self):
        i=W.Z
        g,u=V(6011),V(6014)
        live=hyp(self.rows0.seen(i,g))
        def unpack(y,ly,z,lz,f,lf,eq,tail):
            same=law(self.initial,y,z,ly,lz,tail)
            p,q,*_=self.values(i,at(D.zgt,self.T0),g,y,ly,z,lz,f,lf,eq,u,hyp(LT(u,self.P)))
            value=use(proj(p,0),hyp(R(g,u)))
            changed=rw(same,lambda a:self.stages.test(i,f,a,u,'plain'),value)
            right=use(proj(q,1),changed)
            return intro_all([(u,self.P)],intro(R(g,u),right))
        body=self.get_pair(i,g,live,unpack)
        answer=intro_all([(g,self.C.codes)],intro(live.f,body))
        return check(self.rows0.structure()[0].f,answer)

    def earlier(self):
        t=self.stages
        i,g,r,s,u=vs(6010,5)
        U=self.C.codes
        li,live,lu=given([LT(i,self.T0),self.rows0.seen(suc(i),g),LT(u,self.P)])
        before=lt_trans(li,next_gt(self.T0))
        after=add_lt(li,W.O)
        pattern=self.rows0.structure()[1]
        goal=W.expr[many(pattern,(i,li),(g,hyp(LT(g,U)))).f][2]
        def unpack(y,ly,z,lz,f,lf,eq,tail):
            previous=law(self.pairing,i,y,z,li,ly,lz,tail)
            v,c,d=V(7370),V(7372),V(7373)
            def got(lv,lc,ld,proof):
                first,second,tests=split(proof,3)
                fwd,back=split(many(tests,(f,lf),(u,lu)))
                def child(y,ly,z,lz,tail):
                    base=self.pair_base(i,y,z,f)
                    bound=self.address_in(i,y,z,f,before,ly,lz,lf)
                    gate=self.rows0.seen(i,base)
                    mark=put(gate,[(y,ly),(z,lz),(f,lf)],pair(refl(base),tail))
                    values=self.values(i,before,base,y,ly,z,lz,f,lf,refl(base),u,lu)
                    return (base,bound),mark,values[0],values[1]
                r0,seen0,a,b=child(y,ly,c,lc,first)
                s0,seen1,x,h=child(v,lv,d,ld,second)
                left,right,left1,right1=self.values(suc(i),after,g,y,ly,z,lz,f,lf,eq,u,lu)
                plus=self.transport_pair(left,left1,a,x,fwd)
                minus=self.transport_pair(b,h,right,right1,back)
                return put(goal,[r0,s0],pack(seen0,seen1,intro_all([(u,self.P)],plus),
                                              intro_all([(u,self.P)],minus)))
            return wrap_ex(previous,[v,c,d],got)
        body=self.get_pair(suc(i),g,live,unpack)
        answer=intro_all([(i,self.T0),(g,U)],intro(live.f,body))
        return check(pattern.f,answer)

    def transport_pair(self,a,b,c,d,point):
        _,left,right=W.expr[point.f]
        def move(src,dst,arrow):
            yes=proj(src,0)
            p=-W.expr[yes.f][1]
            return intro(p,use(proj(dst,1),use(arrow,use(yes,hyp(p)))))
        def way(part,p,q):
            l,r=split(part)
            return pair(move(a,p,l),move(b,q,r))
        first=way(hyp(left),c,d)
        second=way(hyp(right),d,c)
        return cases(point,ors(first,second.f),ors(second,first.f,False))

    def scores(self):
        t=self.stages
        i,h,u=vs(7389,3)
        def side(post):
            o=self.short_offset(i,h,post)
            def valid(second):
                col=add(self.P,u) if second else u
                return IF(t.correct(i,h,u,post,second),R(add(o,col),W.Z))
            point=Ball(u,self.P,AND(valid(False),valid(True)))
            tables=[W.sub(f,self.isolation.o,o) for f in self.claim_tables]
            return conj(*tables,point,W.sub(self.little.fits_edit(o),self.level,i))
        return every([(i,t.T),(h,t.M)],AND(side(False),side(True)))

    def short_assignment(self):
        t=self.stages
        i,g,h=vs(6812,3)
        u=V(6305)
        U=self.C.codes
        li,lg,live,lu=given([LT(i,t.T),LT(g,U),self.rows0.seen(suc(i),g),LT(u,self.P)])
        wanted=self.assignments()[0]
        goal=W.expr[many(wanted,(i,li),(g,lg)).f][2]
        targets=[-a for a in W.expr[-goal][1:]]
        def unpack(y,ly,z,lz,f,lf,eq,tail):
            values=self.values(suc(i),add_lt(li,W.O),g,y,ly,z,lz,f,lf,eq,u,lu)
            def assign(post,shift,local,a,b):
                key=t.key(shift,f)
                small,choices=split(law(self.choose_short,i,shift,f,local,lf))
                menu=many(self.public_short,(i,li),(key,small))
                low,high,score,_=split(proj(menu,int(post)),4)
                def adjust(p):
                    _,pos,test=W.expr[p.f]
                    # The row already includes any outer address translation.
                    op,row,_=W.expr[-pos]
                    assert op=='R'
                    return rw(flip(eq0(u)),lambda v:IF(W.syntax(op,row,v),test),p)
                left=adjust(proj(values[a],0))
                p=proj(values[b],1)
                _,neg,yes=W.expr[p.f]
                op,row,_=W.expr[yes]
                assert op=='R'
                right=rw(flip(eq0(u)),lambda v:IF(-neg,W.syntax(op,row,v)),p)
                cmp=proj(inst(choices,u,lu),int(post))
                ok=self.sample.adapt(pair(left,right),cmp,inst(score,u,lu))
                ledger=pack(low,high,intro_all([(u,self.P)],ok))
                return give(targets[int(post)],key,lt_le(small,self.small_keys),pair(small,ledger))
            return pair(assign(False,y,ly,0,2),assign(True,z,lz,3,1))
        data=self.get_pair(suc(i),g,live,unpack)
        answer=intro_all([(i,t.T),(g,U)],intro(live.f,data))
        return check(wanted.f,answer)

    def brief_room(self):
        t=self.stages
        i,h=self.level,V(6602)
        li,lh=given([LT(i,t.T),LT(h,t.M)])
        before=lt0(lh)
        bound=self.C.adj(plus_bounds(before,before),suc(suc(twice(h))),twice(t.M))
        smaller=le_le(weak_lt(next_gt(suc(twice(h)))),bound)
        rules=many(self.public_short,(i,li),(h,lh))
        def direction(post):
            limit=bound if post else smaller
            room=le_le(D.times_l(self.C.high[3],limit),self.short_room)
            *_,fit=split(proj(rules,int(post)),4)
            return pair(room,fit)
        both=pair(direction(False),direction(True))
        result=intro_all([(i,t.T),(h,self.C.codes)],intro(lh.f,both))
        return check(self.little.needs()[1].f,result)

    def criteria(self):
        facts=super().criteria()
        for fact0 in [*self.rows0.structure(),self.assignments()[0],self.little.needs()[1]]:
            facts.remove(fact0)
        return [*facts,self.list_data,self.public_short]

    def conflict(self):
        pair_rules=[self.bottom(),self.earlier(),self.short_assignment(),self.brief_room()]
        stats('short shifts, both descriptions and reader room')
        proof=self.blocked(self.decoded())
        for rule in [*pair_rules,self.full_assignment(),self.reader_room(),self.C.hp]:
            proof=cut(rule,proof)
        return close([],self.criteria(),self.complete(proof))

    def complete(self,proof):return proof


def prove(C):
    t=Lists(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
