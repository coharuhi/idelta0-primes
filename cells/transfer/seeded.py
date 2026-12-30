"""Derive the long permutation mask from the actual seed grid."""
from direct import Direct
from seed_action import Action
from slices import *


class Seeded(Direct):
    def prepare_records(self):
        super().prepare_records()
        self.action=Action(self.sample,self.bits)
        self.mask_from_seed=self.action.lemma()
        self.grid_hits=hyp(self.grid_comparison(self.tag))
        self.raw_material=hyp(self.raw_records())

    def grid_comparison(self,k):
        s=self.action.raw
        x=V(7300)
        def ordered(swap):
            left=IF(probe(self.C,k,x),s.direct_test(s.f,x,swap))
            right=IF(s.direct_test(s.f,x,not swap),probe(self.C,add(k,self.P),x))
            return Ball(x,self.D,AND(left,right))
        return OR(ordered(False),ordered(True))

    def raw_records(self):
        k=self.tag
        data=AND(self.sample.inside.f,self.grid_hits.f)
        return Ball(k,self.C.codes,IF(self.rows0.long(k),some(self.record_args()[1:],data)))

    def bridge(self,assumption,matched):
        x,z=vs(7300,2)
        lx,lz=given([LT(x,self.D),LT(z,self.D)])
        same=hyp(self.bits.xor(self.D,self.shift,x,z))
        compare=split(at(use(many(matched,(x,lx),(z,lz)),same),self.sample.f))
        def direction(rows,swap):
            yes,no=split(inst(rows,x,lx))
            forward=proj(compare[swap],0)
            back=proj(compare[1-swap],1)
            p=-W.expr[yes.f][1]
            q=-W.expr[back.f][1]
            one=intro(p,use(forward,use(yes,hyp(p))))
            two=intro(q,use(no,use(back,hyp(q))))
            return intro_all([(x,self.D),(z,self.D)],intro(same.f,pair(one,two)))
        _,a,b=W.expr[assumption.f]
        _,u,v=W.expr[self.ordered.f]
        return cases(assumption,ors(direction(hyp(a),0),v),ors(direction(hyp(b),1),u,False))

    def derive_records(self):
        k,U=self.tag,self.C.codes
        lk,mark=given([LT(k,U),self.rows0.long(k)])
        old=use(inst(self.raw_material,k,lk),mark)
        dest=some(self.record_args(),AND(self.sample.inside.f,self.ordered.f))
        def unpack(*info):
            inside,assumption=split(info[-1])
            def ready(lm,matched):
                rows=self.bridge(assumption,matched)
                values=[self.shift,self.sample.seed,*self.sample.A,self.sample.f]
                return put(dest,list(zip(values,[lm,*info[:-1]])),pair(inside,rows))
            return get(self.mask_from_seed,self.shift,ready)
        placed=wrap_ex(old,[t for t,_ in self.record_args()[1:]],unpack)
        answer=intro_all([(k,U)],intro(mark.f,placed))
        return check(self.material.f,answer)

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.material)
        return [*facts,self.raw_material]

    def full_assignment(self):
        return cut(self.derive_records(),super().full_assignment())


def prove(C):
    t=Seeded(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
