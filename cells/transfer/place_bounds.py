"""Binary places multiply. Every positive number lies between two
successive places. All induction matrices have bounded quantifiers."""
from place_products import *
from book import first


class Growth:
    def __init__(self,b):
        self.b=b
        self.unit=self.bottom()
        self.step=self.successor()
        self.product=self.multiply()
        self.floor=self.round_down()
        self.products=PlaceProducts(b)

    def bottom(self):
        z=V(7012)
        hit=hyp(self.b.hit(W.Z,z))
        bad=lt_le(hyp(LT(z,W.O)),one_le(proj(hit,0)))
        small=prove_by_contra(hit.f,bad,pa(15,z))
        return pair(pair(pa(6),self.b.unit),intro_all([(z,W.O)],small))

    def successor(self):
        b=self.b
        i,u,v,t=vs(2790,4)
        pl=hyp(b.place(i,u))
        pos,log=split(proj(pl,0))
        hit=pair(twice_pos(pos),proj(law(b.rec,u,i,log),0))
        exists=first(lambda x:b.hit(suc(i),x),suc(twice(u)),twice(u),hit,next_gt(twice(u)),7010)
        def picked(_,large):
            def previous(_,data):
                low,eq=split(data)
                unique=first_unique(t,u,low,pl)
                return rw(trans(eq,lift(unique,twice)),lambda x:b.place(suc(i),x),large)
            return get(law(b.prev,i,v,large),t,previous)
        return close([i,u],[pl],get(exists,v,picked))

    def multiply(self):
        b=self.b
        i,u,j,v,N,t=vs(2797,6)
        anchor=hyp(b.place(i,u))
        def body(a):
            return Ball(v,suc(N),IF(b.place(a,v),b.place(add(i,a),mul(u,v))))
        small=hyp(b.place(W.Z,v))
        one=first_unique(W.O,v,self.unit,small)
        at0=rw(flip(pa(1,i)),lambda x:b.place(x,u),anchor)
        value=trans(flip(pa(10,u)),lift(one,lambda x:mul(u,x)))
        base=rw(value,lambda x:b.place(add(i,W.Z),x),at0)
        start=intro_all([(v,suc(N))],intro(small.f,base))
        lv,large=given([LT(v,suc(N)),b.place(suc(j),v)])
        def previous(lt,pair0):
            low,same=split(pair0)
            old=use(inst(hyp(body(j)),t,lt_trans(lt,lv)),low)
            twice0=law(self.step,add(i,j),mul(u,t),old)
            ix=b.norm(suc(add(i,j)),add(i,suc(j)))
            change=trans(flip(pa(14,u,t,t)),lift(flip(same),lambda n:mul(u,n)))
            here=rw(ix,lambda n:b.place(n,twice(mul(u,t))),twice0)
            return rw(change,lambda x:b.place(add(i,suc(j)),x),here)
        step=intro_all([(v,suc(N))],intro(large.f,get(law(b.prev,j,v,large),t,previous)))
        lemma=induction(j,body(j),start,step)
        v=V(2803)
        return close([i,u],[anchor],gens([j,v],inst(at(gen(N,lemma),v,j),v,next_gt(v))))

    def rounded(self,x):
        i,t=vs(2804,2)
        return some([(i,x),(t,suc(x))],AND(self.b.place(i,t),LT(x,twice(t))))

    def round_down(self):
        b=self.b
        n,x,q,r,i,t=vs(2806,6)
        def yes(x):return IF(LT(W.Z,x),self.rounded(x))
        def inv(n):return Ball(x,n,yes(x))
        empty=absurd(hyp(LT(x,W.Z)),pa(5,x),yes(x))
        start=intro_all([(x,W.Z)],empty)
        pn=hyp(LT(W.Z,n))
        def given_parity(eq,odd):
            if odd:eq=trans(eq,b.norm(D.data(eq)[1],suc(twice(q))))
            def zero(e):
                same=trans(eq,lift(flip(e),lambda y:suc(twice(y)) if odd else twice(y)))
                if not odd:
                    bad=H(trans(same,pa(1,W.Z)),pn)
                    return absurd(bad,pa(15,W.Z),self.rounded(n))
                unit=trans(same,b.norm(suc(twice(W.Z)),W.O))
                upper=L(flip(unit),next_gt(W.O))
                return put(self.rounded(n),[(W.Z,pn),(W.O,under(one_le(pn)))],pair(self.unit,upper))
            def positive(pq):
                above=add_pos_left(q,pq)
                if odd:above=lt_trans(above,next_gt(twice(q)))
                lq=H(flip(eq),above)
                earlier=use(inst(hyp(inv(n)),q,lq),pq)
                def lift_level(li,lt,data):
                    place,upper=split(data)
                    large=law(self.step,i,t,place)
                    before=D.from_succ(t,q,lt)
                    bound=plus_bounds(before,before)
                    if odd:
                        bound=le_le(bound,weak_lt(next_gt(twice(q))))
                        jump=D.discard(q,twice(t),upper)
                        small=next_gt(suc(twice(q)))
                        small=H(b.norm(suc(suc(twice(q))),twice(suc(q))),small)
                        upper=lt_le(small,plus_bounds(jump,jump))
                    else:upper=twice_lt(upper)
                    entry=[(suc(i),le_lt(D.discard(i,q,li),lq)),
                           (twice(t),under(right(flip(eq),bound)))]
                    return put(self.rounded(n),entry,pair(large,L(flip(eq),upper)))
                return wrap_ex(earlier,[i,t],lift_level)
            return caseZero(q,zero,positive)
        found=Powers(b).parity(n,q,r,lambda _,e:given_parity(e,False),lambda e:given_parity(e,True))
        last=intro(pn.f,found)
        lx=hyp(LT(x,suc(n)))
        def move(e):return rw(flip(e),yes,last)
        rule=with_le(D.from_succ(x,n,lx),lambda l:inst(hyp(inv(n)),x,l),move)
        step=intro_all([(x,suc(n))],rule)
        proof=induction(n,inv(n),start,step)
        x=V(2813)
        return gen(x,inst(at(proof,suc(x)),x,next_gt(x)))

    def monotone(self,i,j,u,v,low,high,le):
        t=V(2812)
        here=self.products.locate(j,v,high)
        def found(lt,at_i):
            same=first_unique(t,u,at_i,low)
            return left(same,D.from_succ(t,v,lt))
        return get(law(here,i,le),t,found)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    g=Growth(b)
    finish(pack(g.unit,g.step,g.product,g.floor))


if __name__=='__main__':prove(*sys.argv[1:])
