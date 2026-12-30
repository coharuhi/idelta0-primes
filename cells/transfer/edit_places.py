"""Every slot passing the divisor test is a genuine binary place.
The exponent fits below the length of the slot list in bits."""
from types import SimpleNamespace
from place_bounds import *
from aligned import dy_factor
from prefix_edit import dy


class EditPlaces:
    def __init__(self,g):
        self.g,self.b=g,g.b
        self.exponents=self.induct()

    def located(self,x):
        j=V(2945)
        return Bex(j,x,self.b.place(j,x))

    def induct(self):
        b=self.b
        n,x,q,j=vs(2946,4)
        def rule(x):return IF(dy(x),self.located(x))
        def inv(n):return Ball(x,n,rule(x))
        base=intro_all([(x,W.Z)],absurd(hyp(LT(x,W.Z)),pa(5,x),rule(x)))
        now=hyp(dy(n))
        positive,divisors=split(now)
        def big(gt):
            one=under(one_le(positive))
            even=apply(many(divisors,(n,next_gt(n)),(W.O,one)),pa(10,n),gt)
            def half(_,eq):
                def zero(e):
                    changed=trans(flip(eq),lift(flip(e),twice))
                    small=H(trans(changed,pa(1,W.Z)),positive)
                    return absurd(small,pa(15,W.Z),self.located(n))
                def smaller(pq):
                    less=H(eq,add_pos_left(q,pq))
                    top=trans(b.norm(mul(q,twice(W.O)),twice(q)),eq)
                    low=dy_factor(SimpleNamespace(C=b),q,twice(W.O),pq,at(D.zgt,W.O),
                                  rw(flip(top),dy,now))
                    before=use(inst(hyp(inv(n)),q,less),low)
                    def lift_place(lj,pl):
                        step=law(self.g.step,j,q,pl)
                        bound=le_lt(D.discard(j,q,lj),less)
                        return give(self.located(n),suc(j),bound,rw(eq,lambda t:b.place(suc(j),t),step))
                    return get(before,j,lift_place)
                return caseZero(q,zero,smaller)
            return get(even,q,half)
        def unit(e):return give(self.located(n),W.Z,positive,rw(e,lambda t:b.place(W.Z,t),self.g.unit))
        last=intro(now.f,with_le(one_le(positive),big,unit))
        lx=hyp(LT(x,suc(n)))
        value=with_le(D.from_succ(x,n,lx),lambda l:inst(hyp(inv(n)),x,l),lambda e:rw(flip(e),rule,last))
        step=intro_all([(x,suc(n))],value)
        result=induction(n,inv(n),base,step)
        x=V(2954)
        return gen(x,inst(at(result,suc(x)),x,next_gt(x)))

    def lemma(self):
        m,L0,x,j=vs(2950,4)
        at_top,below,slot=given([self.b.place(m,L0),LE(x,L0),dy(x)])
        goal=Bex(j,suc(m),AND(LT(j,x),self.b.place(j,x)))
        def exponent(lj,pl):
            too=hyp(LT(m,j))
            above=self.g.monotone(suc(m),j,twice(L0),x,law(self.g.step,m,L0,at_top),
                                  pl,D.discard(m,j,too))
            greater=add_pos_left(L0,parts(at_top,[0,0]))
            small=prove_by_contra(too.f,greater,le_le(above,below))
            return give(goal,j,under(small),pair(lj,pl))
        result=get(law(self.exponents,x,slot),j,exponent)
        return close([m,L0,x],[at_top,below,slot],result)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(EditPlaces(Growth(b)).lemma())


if __name__=='__main__':prove(*sys.argv[1:])
