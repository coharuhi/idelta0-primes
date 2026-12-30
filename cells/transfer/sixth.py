"""A sixth root of H pays for the fourth power of the window width."""
from ambient import *

sys.setrecursionlimit(max(sys.getrecursionlimit(),30000))


def fourth(x):return sq(sq(x))
def cube(x):return mul(sq(x),x)


class Sixth:
    def __init__(self,g):
        self.b,self.g=g.b,g
        self.scale=fourth(num(1024))
        self.start=self.initial()
        self.bound=self.estimates()

    def constant(self,k):
        hit=self.g.unit
        for i in range(k):
            hit=law(self.g.step,num(i),num(2**i),hit)
            hit=rw(self.b.norm(suc(num(i)),num(i+1)),lambda n:self.b.place(n,num(2**(i+1))),hit)
        return hit

    def initial(self):
        def power4(k):
            hit=self.constant(k)
            x=num(2**k)
            pl=law(self.g.product,num(k),x,hit,num(k),x,hit)
            return law(self.g.product,num(2*k),sq(x),pl,num(2*k),sq(x),pl)
        result=law(self.g.product,num(40),self.scale,power4(10),num(24),fourth(num(64)),power4(6))
        return rw(self.b.norm(add(num(40),num(24)),num(64)),
                  lambda n:self.b.place(n,mul(self.scale,fourth(num(64)))),result)

    def advance(self,i,big):
        # (i+1)^4 - i^4 <= 15 i^3 <= i^4.
        b=self.b
        enough=b.derive(num(15),i,big,pa(5,num(49)))
        pos=lt_le(positive_num(15),enough)
        step=one_le(pos)
        low=b.adj(P.scale(i,step),i,sq(i))
        mid=b.adj(P.scale(sq(i),step),sq(i),cube(i))
        return b.derive(fourth(suc(i)),twice(fourth(i)),P.scale(cube(i),enough),
                        P.scale(num(11),mid),P.scale(num(5),low),step)

    def estimates(self):
        i,v,N,t=vs(2836,4)
        b,g=self.b,self.g
        def size(n):return mul(self.scale,fourth(n))
        def row(n):return Ball(v,suc(N),IF(b.place(n,v),LE(size(n),v)))
        def body(n):return IF(LE(num(64),n),row(n))
        small=hyp(LE(num(64),W.Z))
        start=intro(small.f,absurd(positive_num(64),small,row(W.Z)))
        lp,pl,big=given([LT(v,suc(N)),b.place(suc(i),v),LE(num(64),suc(i))])
        def equal(eq):
            aligned=rw(eq,lambda n:b.place(n,size(num(64))),self.start)
            same=first_unique(size(num(64)),v,aligned,pl)
            return left(lift(eq,size),same_le(same))
        def previous(less):
            guard=D.from_succ(num(64),i,less)
            def low(lt,data):
                place,eq=split(data)
                ih=use(hyp(body(i)),guard)
                already=use(inst(ih,t,lt_trans(lt,lp)),place)
                growth=P.scale(self.scale,self.advance(i,guard))
                goal=right(pa(14,self.scale,fourth(i),fourth(i)),growth)
                return le_le(goal,right(flip(eq),plus_bounds(already,already)))
            return get(law(b.prev,i,v,pl),t,low)
        proof=with_le(big,previous,equal)
        step=intro(big.f,intro_all([(v,suc(N))],intro(pl.f,proof)))
        return gen(N,induction(i,body(i),start,step))

    def width(self,e):return mul(num(12),mul(num(6),e))

    def six(self,U):return sq(cube(U))

    def statement(self,e,H0):
        b,g=self.b,self.g
        U=V(2840)
        h=mul(num(6),e)
        w=self.width(e)
        large,pl=given([LE(num(64),e),b.place(h,H0)])
        def facts(u):
            return conj(b.place(e,u),EQ(self.six(u),H0),LE(fourth(mul(num(8),w)),u),
                        LE(mul(num(64),w),H0))
        target=Bex(U,suc(H0),facts(U))
        def found(lu,hit):
            twice0=law(g.product,e,U,hit,e,U,hit)
            three=law(g.product,twice(e),sq(U),twice0,e,U,hit)
            ix=add(twice(e),e)
            six0=law(g.product,ix,cube(U),three,ix,cube(U),three)
            at_h=rw(b.norm(twice(ix),h),lambda n:b.place(n,self.six(U)),six0)
            match=first_unique(self.six(U),H0,at_h,pl)
            bound=use(inst(use(at(self.bound,H0,e),large),U,lu),hit)
            x,y=vs(2841,2)
            remove=gens([x,y],b.norm(fourth(mul(x,y)),mul(fourth(x),fourth(y))))
            size=left(flip(at(remove,num(1024),e)),bound)
            enough=b.derive(mul(num(8),w),mul(num(1024),e),P.scale(num(448),pa(5,e)))
            once=mul_le(enough,enough)
            paid=le_le(mul_le(once,once),size)
            # The square already dominates 64 times the width.
            pos=product(positive_num(12),product(positive_num(6),lt_le(positive_num(64),large)))
            cap=product(positive_num(8),pos)
            rect=gen(x,b.norm(mul(num(64),sq(x)),sq(mul(num(8),x))))
            small=right(at(rect,w),P.scale(num(64),D.factor(pos,w)))
            room=le_le(small,D.factor(product(cap,cap),sq(mul(num(8),w))))
            fit=le_le(room,paid)
            raw=pack(hit,match,paid,le_le(fit,D.from_succ(U,H0,lu)))
            return give(target,U,lu,raw)
        le=b.derive(e,h,P.scale(num(5),pa(5,e)))
        located=law(g.products.locate(h,H0,pl),e,le)
        return close([e,H0],[large,pl],get(located,U,found))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    f=Sixth(Growth(b))
    finish(f.statement(*vs(2843,2)))


if __name__=='__main__':prove(*sys.argv[1:])
