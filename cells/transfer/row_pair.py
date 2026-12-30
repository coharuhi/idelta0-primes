"""The two arithmetic words presented to a long test are G and G xor e_i."""
from neighbours import *


def negated(proof):
    """From P iff Q get not P iff not Q."""
    f,g=split(proof)
    def back(imp):
        _,np,q=W.expr[imp.f]
        return intro(-q,contrapose(use(imp,hyp(-np)),-np))
    return pair(back(g),back(f))


def mux(sel,yes,no):
    return AND(IF(sel,yes),IF(-sel,no))


def selected(sel,yes,no,branch):
    """(sel ? yes : no) is equivalent to the chosen branch."""
    out=mux(sel,yes,no)
    t=branch.f==sel
    assert t or branch.f==-sel
    chosen=yes if t else no
    other=no if t else yes
    forward=use(proj(hyp(out),0 if t else 1),branch)
    active=intro(branch.f,hyp(chosen))
    idle=intro(-branch.f,absurd(branch,hyp(-branch.f),other))
    backward=pair(active,idle) if t else pair(idle,active)
    return pair(intro(out,forward),intro(chosen,backward))


class RowPair(Neighbours):
    def __init__(self,path,design):
        super().__init__(path,design)
        self.i=index(self.A,self.d)
        self.limits=given([LT(a,self.d) for a in self.A])
        self.inside=hyp(LT(self.i,self.h))
        self.topX=hyp(self.b.place(self.h,self.X))
        self.two=twice(W.O)
        self.bound=self.words.cap(self.X)

    def test_digit(self,c,x,b,j):
        return mux(EQ(self.i,j),EQ(b,W.O),self.lookup(c,j,x))

    def test_word(self,c,x,b,z):
        j=V(1915)
        return Ball(j,self.h,iff(self.bits.bit(self.X,z,j),self.test_digit(c,x,b,j)))

    def all_inputs(self):
        # Even an arbitrary code, chosen before beta, defines a function.
        c,x,b,t,u,v,p=vs(2010,7)
        sep=self.bits.separate(self.X,self.h,self.topX)
        data=self.encode(self.X,self.h,self.topX,sep,
                         lambda j:self.test_digit(c,x,b,j),t,u,v,p)
        return intro_all([(c,self.bound),(x,self.U),(b,self.two)],data)

    def at_free_row(self,x,lx):
        # Replacing A by x gives x itself as the input to the common bit.
        t=V(1915)
        eq=refl(evaluate(self.A,t))
        entry=self.entry(x,t)
        read=reverse(selected(eq.f,entry,self.background(t,evaluate(self.A,t)),eq))
        patch=intro_all([(t,self.w)],read)
        beta=self.beta(x)
        out=self.direct(self.i,x)
        pos=give(self.output(self.A,x),x,lx,pair(patch,hyp(beta)))
        yes=put(out,list(zip(self.A,self.limits)),pair(refl(self.i),pos))
        B=vs(1970,3)
        def from_row(l0,l1,l2,data):
            same,hit=split(data)
            eqs=self.same_triple(B,self.A,[l0,l1,l2],self.limits,flip(same))
            for k,e in enumerate(eqs):
                hit=rw(e,lambda v:self.output([*self.A[:k],v,*B[k+1:]],x),hit)
            u=V(1916)
            def on_word(lu,data):
                match,value=split(data)
                j=V(7088)
                lj=hyp(LT(j,self.w))
                point=together(inst(match,j,lj),reverse(inst(patch,j,lj)))
                equal=use(many(self.separate,(u,lu),(x,lx)),intro_all([(j,self.w)],point))
                return rw(equal,self.beta,value)
            return get(hit,u,on_word)
        back=wrap_ex(hyp(out),B,from_row)
        return pair(intro(beta,yes),intro(out,back))

    def generated_digit(self,j,x,flip_bit):
        d=self.direct(j,x)
        return mux(EQ(self.i,j),-d,d) if flip_bit else d

    def generated(self,x,z,flip_bit):
        j=V(1915)
        return Ball(j,self.h,iff(self.bits.bit(self.X,z,j),self.generated_digit(j,x,flip_bit)))

    def both_words(self,c,all_rows,x,lx,b,z):
        j=V(1915)
        lj=hyp(LT(j,self.h))
        eq=EQ(self.i,j)
        D=self.direct(j,x)
        L=self.lookup(c,j,x)
        bit=EQ(b,W.O)
        beta=self.beta(x)
        free=self.at_free_row(x,lx)
        goal=self.test_word(c,x,b,z)
        def one(flip_bit):
            # First compare one output position, then lift that equivalence
            # to the two graphs of the whole H-bit word.
            compare=iff(bit,-beta if flip_bit else beta)
            target=self.generated(x,z,flip_bit)
            def same(e):
                step=selected(eq,bit,L,e)
                at_j=rw(e,lambda k:iff(beta,self.direct(k,x)),free)
                actual=negated(at_j) if flip_bit else at_j
                proof=together(together(step,hyp(compare)),actual)
                if flip_bit:
                    proof=together(proof,reverse(selected(eq,-D,D,e)))
                return proof
            def other(ne):
                step=selected(eq,bit,L,ne)
                entry=inst(use(inst(all_rows,j,lj),ne),x,lx)
                proof=together(step,entry)
                if flip_bit:
                    proof=together(proof,reverse(selected(eq,-D,D,ne)))
                return proof
            step=decide(eq,same,other)
            def way(src,move):
                d=together(inst(hyp(src),j,lj),move)
                return intro(src,intro_all([(j,self.h)],d))
            return intro(compare,pair(way(goal,step),way(target,reverse(step))))
        return pair(one(False),one(True))

    def agree(self):
        c,x,b,z=vs(2010,4)
        args=[(x,self.U),(b,self.two),(z,self.X)]
        def statements(flip_bit):
            beta=self.beta(x)
            cmp=iff(EQ(b,W.O),-beta if flip_bit else beta)
            return IF(cmp,iff(self.test_word(c,x,b,z),self.generated(x,z,flip_bit)))
        agreement=every(args,AND(statements(False),statements(True)))
        goal=Bex(c,self.bound,agreement)
        def from_code(lc,proof):
            each=self.both_words(c,proof,x,hyp(LT(x,self.U)),b,z)
            return give(goal,c,lc,intro_all(args,each))
        return get(self.packed(),c,from_code)

    def theorem(self):
        # The first number of logarithm h is X. This supplies both
        # positivity and the logarithm used to pack the neighbouring rows.
        whole=pack(self.real,self.all_inputs(),self.agree())
        px,log=split(proj(self.topX,0))
        whole=cut(px,cut(log,whole))
        return close([self.X,self.h,self.U,self.w,self.d,*self.A],
                     [self.topX,self.top,self.pw,self.pd,self.height,
                      *self.limits,self.inside],whole)


def prove():
    setup(sys.argv[2])
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    design=specialize.copy('design',R,directory=Path(sys.argv[3]))
    obj=RowPair(sys.argv[1],design)
    finish(obj.theorem())


if __name__=='__main__':prove()
