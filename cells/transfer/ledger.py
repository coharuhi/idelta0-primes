"""One public entry controls every slice of a long comparison.
This is the input order and the exact predicate of Advice.predictions.
"""
from long_tests import *
from slices import Advice,reference_bit
from types import SimpleNamespace


class SliceTests(Tests):
    def dimensions(self):
        # The doubling proof uses p=H^4 and the p^3 possible free rows.
        self.X,self.h=vs(1900,2)
        self.w,self.d=vs(7120,2)
        self.A=vs(7122,3)
        self.p=sq(sq(self.h))
        self.P=sq(self.p)
        self.U=mul(self.p,self.P)
        self.L=sq(self.P)

    long_offset=Advice.long_offset
    predictions=Advice.predictions

    def __init__(self,kit):
        design=specialize.copy('design',R,directory=kit)
        super().__init__(kit/'capacity.lk',design)
        self.start0,self.stride=vs(6300,2)
        self.T0=V(6000)
        self.C=SimpleNamespace(codes=V(6409))
        self.g,self.f=vs(7125,2)
        self.lf=hyp(LT(self.f,self.L))
        self.public=hyp(self.public_scores())
        self.operational=hyp(self.comparison(self.g))
        self.datum=[self.seed,*self.A,self.f]
        self.params=[self.w,self.d,self.rule,self.testbase]
        self.guards=[self.topX,self.top,self.pw,self.pd,self.height]

    def comparison(self,g):
        x=V(7127)
        def ordered(swap):
            left=IF(R(g,x),self.direct_test(self.f,x,swap))
            right=IF(self.direct_test(self.f,x,not swap),R(add(g,self.P),x))
            return Ball(x,self.U,AND(left,right))
        return OR(ordered(False),ordered(True))

    def public_at(self,h,y):
        t=V(6305)
        x=add(mul(y,self.P),t)
        o=self.long_offset(h,y)
        def implication(second):
            i=add(self.P,t) if second else t
            return IF(self.correct(h,x,second),reference_bit(self,o,i))
        return Ball(t,self.P,AND(implication(False),implication(True)))

    def public_scores(self):
        h,y=vs(7128,2)
        return every([(h,self.capacity),(y,self.p)],self.public_at(h,y))

    def assignment(self,g):
        h=V(7130)
        y=V(6815)
        predictions=self.predictions(g,add(g,self.P),mul(y,self.P),self.long_offset(h,y))
        return Bex(h,self.capacity,Ball(y,self.p,predictions))

    def adapt(self,rows,choices,accepted):
        """Compose the two directed test comparisons with the actual hits."""
        before,after=split(rows)
        score=split(accepted)
        def way(case,swapped):
            f,g=split(case)
            a,b=score[::-1] if swapped else score
            src=-W.expr[before.f][1]
            dst=W.expr[after.f][2]
            left=use(a,use(f,use(before,hyp(src))))
            other=contrapose(use(after,hyp(-W.expr[after.f][1])),-W.expr[after.f][1])
            right=use(b,use(g,other))
            return pair(intro(src,left),intro(-dst,right))
        _,u,v=W.expr[choices.f]
        p,q=way(hyp(u),False),way(hyp(v),True)
        return cases(choices,ors(p,q.f),ors(q,p.f,False))

    def prove_slices(self):
        c=V(7112)
        y,t=V(6815),V(6305)
        ly,lt=given([LT(y,self.p),LT(t,self.P)])
        g=self.g
        goal=self.assignment(g)
        positive=self.pH
        for _ in range(4):positive=product(positive,positive)
        tables=cut(positive,self.select())
        def ready(lc,proof):
            low,high,across=split(inst(proof,self.f,self.lf),3)
            x=add(mul(y,self.P),t)
            pos=self.pH
            for _ in range(3):pos=product(pos,pos)
            inside=within(pos,ly,lt)
            lx=H(pa(12,self.P,self.p),L(lift(pa(12,self.P,y),lambda m:add(m,t)),inside))
            choices=inst(across,x,lx)
            def orientation(rows,swapped):
                h=self.key(c,self.f,W.O if swapped else W.Z)
                lh=high if swapped else low
                accepted=many(self.public,(h,lh),(y,ly),(t,lt))
                result=self.adapt(inst(rows,x,lx),proj(choices,int(swapped)),accepted)
                packed=intro_all([(y,self.p),(t,self.P)],result)
                return give(goal,h,lh,packed)
            _,l,r=W.expr[self.operational.f]
            return cases(self.operational,orientation(hyp(l),False),orientation(hyp(r),True))
        return get(tables,c,ready)

    def theorem(self):
        general=[self.X,self.h,*self.params,self.T0,self.start0,self.stride,self.C.codes]
        extra=[*self.limits,self.inside,self.lf,self.operational]
        claim=close([*self.datum,self.g],extra,self.prove_slices())
        return close(general,[*self.guards,self.public],claim)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    obj=SliceTests(Path(directory))
    finish(obj.theorem())


if __name__=='__main__':prove(*sys.argv[1:])
