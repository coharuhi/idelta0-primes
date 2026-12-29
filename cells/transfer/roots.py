"""Count roots by factoring off one linear term. The assumptions concern
only one polynomial, one root, a quotient and preservation of other roots.
"""
from short import *


class Roots:
    def __init__(self,C,d,r):
        self.C=C
        self.degree,self.zeros=vs(6700,2)
        self.d,self.r=d,r
        self.max=add(d,r)
        self.p=sq(sq(C.H))
        self.U=C.codes
        self.lp=le_le(D.factor(C.high[2],self.p),D.factor(C.high[2],sq(self.p)))
        f=V(6702)
        self.counts=C.sum('roots of a polynomial',[f],self.lp,self.bit(f))
        self.count=C.family(self.counts)
        self.empty,self.factor=self.conditions()
        self.bounds=self.prove_bounds()
        stats('root bound by division')

    def at_degree(self,f,d):return R(add(self.degree,d),f)
    def zero(self,f,y):return R(add(self.zeros,f),y)
    def bit(self,f):return Indicator(self.C,lambda y:self.zero(f,y))

    def conditions(self):
        f,y,i,g,x=vs(6703,5)
        U,p=self.U,self.p
        base=Ball(f,U,IF(self.at_degree(f,W.Z),Ball(y,p,-self.zero(f,y))))
        inherit=Ball(y,p,chain(self.zero(f,y),-EQ(y,x),self.zero(g,y)))
        peel=Bex(g,U,AND(self.at_degree(g,i),inherit))
        step=every([(i,self.max),(f,U),(x,p)],chain(self.at_degree(f,suc(i)),self.zero(f,x),peel))
        return given([base,step])

    def no_roots(self,f,absent):
        u=V(6708)
        col=self.count(f)
        def start(xs):return same_le(col.zero(xs[0]))
        def advance(lu,prev,old,now):
            e=col.step(u,lu,now[0],old[0],self.bit(f).value(u,inst(absent,u,lu)))
            return left(flip(trans(e,pa(1,old[0][0]))),prev)
        return fold(self.p,u,6709,lambda t:[(col,t)],lambda t,x:(x,W.Z),start,advance)

    def removed(self,f,g,x,keep):
        # Before the removed point the new prefix dominates. Everywhere
        # else it can lag behind by at most one.
        u=V(6711)
        F,G=self.count(f),self.count(g)
        def prop(j,a,b):return AND(LE(a,suc(b)),IF(LE(j,x),LE(a,b)))
        def start(xs):
            a,b=xs
            same=same_le(trans(F.zero(a),flip(G.zero(b))))
            return pair(le_le(same,weak_lt(next_gt(b[0]))),intro(LE(W.Z,x),same))
        def advance(lu,prev,old,now):
            less,early=split(prev)
            def terms(A,B):
                first=F.step(u,lu,now[0],old[0],A)
                second=G.step(u,lu,now[1],old[1],B)
                first0,_=split(A[2])
                second0,_=split(B[2])
                early0=hyp(LE(suc(u),x))
                ux=lt_le(next_gt(u),early0)
                def hit(p):
                    def removed_here(eq):
                        prior=use(early,right(eq,pa(15,u)))
                        top=self.C.derive(now[0][0],suc(now[1][0]),prior,same_le(first),
                                          same_le(flip(second)),same_le(use(first0,p)),pa(5,B[0]))
                        low=absurd(H(flip(eq),ux),pa(15,u),LE(now[0][0],now[1][0]))
                        return pair(top,intro(early0.f,low))
                    def retained(diff):
                        root=apply(inst(keep,u,lu),p,diff)
                        le=same_le(trans(use(first0,p),flip(use(second0,root))))
                        return move(le)
                    return decide(EQ(u,x),removed_here,retained)
                def move(le):
                    def add1(a,b,p):
                        return self.C.derive(a,b,p,le,same_le(first),same_le(flip(second)))
                    a,b=now[0][0],now[1][0]
                    before=add1(a,b,use(early,weak_lt(ux)))
                    return pair(add1(a,suc(b),less),intro(early0.f,before))
                def skip(miss):
                    eq=use(proj(A[2],1),miss)
                    return move(left(flip(eq),pa(5,B[0])))
                return decide(self.zero(f,u),hit,skip)
            return self.bit(f).pick(u,lambda a:self.bit(g).pick(u,lambda b:terms(a,b)))
        return induct(self.p,u,6712,lambda j:[(F,j),(G,j)],prop,start,advance)

    def prove_bounds(self):
        d,f,x,g,a,b=vs(6716,6)
        U=self.U
        lf=hyp(LT(f,U))
        F=self.count(f)
        A=F.given(self.p,a)
        def prop(t):
            one=IF(self.at_degree(f,t),schema([A],LE(a,t)))
            return IF(LE(t,self.max),Ball(f,U,one))
        def wrap(t,p):
            value=intro(self.at_degree(f,t),claim([A],p))
            return intro(LE(t,self.max),intro_all([(f,U)],value))
        absent=use(inst(self.empty,f,lf),hyp(self.at_degree(f,W.Z)))
        start=wrap(W.Z,take(self.no_roots(f,absent),A))
        ld=lt_le(next_gt(d),hyp(LE(suc(d),self.max)))
        ih=use(hyp(prop(d)),weak_lt(ld))
        deg=hyp(self.at_degree(f,suc(d)))
        exists=Bex(x,self.p,self.zero(f,x))
        def no(miss):
            eq=LT(x,self.p)
            bad=give(exists,x,hyp(eq),hyp(self.zero(f,x)))
            none=intro_all([(x,self.p)],prove_by_contra(self.zero(f,x),bad,miss))
            return le_le(take(self.no_roots(f,none),A),pa(5,suc(d)))
        def yes(found):
            def hit(lx,root):
                quotient=apply(many(self.factor,(d,ld),(f,lf),(x,lx)),deg,root)
                def got(lg,data):
                    degree,keep=split(data)
                    bound=use(inst(ih,g,lg),degree)
                    comp=self.removed(f,g,x,keep)
                    def combine0(B):
                        le=proj(take(comp,A,B),0)
                        return le_le(le,D.add_r(take(bound,B),W.O))
                    return read([(self.count(g),self.p,b)],combine0)
                return get(quotient,g,got)
            return get(found,x,hit)
        step=wrap(suc(d),decide(exists,yes,no))
        return induction(d,prop(d),start,step)

    def limited(self,d,small,f,lf,deg):
        return use(inst(use(at(self.bounds,d),small),f,lf),deg)


def prove(C):
    C.codes,d,r=vs(6722,3)
    f=Roots(C,d,r)
    proof=close([],[f.empty,f.factor],f.bounds)
    return gens([C.codes,d,r,f.degree,f.zeros],pair(f.counts,proof))


if __name__=='__main__':export(prove,*sys.argv[1:])
