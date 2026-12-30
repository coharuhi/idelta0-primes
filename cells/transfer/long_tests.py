"""One public index per oriented long test, with no private seed parameters.
The final two predictions have the polarity used by slices.Advice.
"""
from copy import copy
from row_pair import *
from bias import address_pair


def pair_code(b,q,r):
    return add(mul(b,q),r)


def within(pos,quotient,remainder):
    """Given q<Q and r<b, prove b*q+r < b*Q."""
    b=D.data(pos)[1]
    q,Q=D.data(quotient)
    r,_=D.data(remainder)
    word=pair_code(b,q,r)
    _,upper=D.under(b,word,pos,q,r,remainder,refl(word))
    return lt_le(upper,D.times_l(pos,lt0(quotient)))


class Tests(RowPair):
    def __init__(self,path,design):
        self.seed,self.rule,self.testbase,self.L=vs(7100,4)
        super().__init__(path,design)
        self.pH=le_lt(pa(5,self.i),self.inside)
        self.pL=hyp(LT(W.Z,self.L))
        self.p2=at(D.zgt,W.O)
        self.capacity=mul(self.two,mul(self.L,mul(self.h,self.bound)))
        self.symbols=[self.X,self.h,self.U,self.w,self.d,*self.A,
                      self.seed,self.rule,self.testbase,self.L]
        self.conditions=[self.topX,self.top,self.pw,self.pd,self.height,
                         *self.limits,self.inside,self.pL]

    def background(self,t,z):return R(add(self.seed,t),z)
    def beta(self,u):return R(self.rule,u)
    def accepts(self,f,z):return R(add(self.testbase,f),z)

    def digits(self,A,c,f,e):
        i=index(A,self.d)
        body=pair_code(self.h,c,i)
        return pair_code(self.two,pair_code(self.L,body,f),e)

    def key(self,c,f,e):return self.digits(self.A,c,f,e)

    def small(self,lc,lf,le):
        high=within(self.pH,lc,self.inside)
        return within(self.p2,within(self.pL,high,lf),le)

    def digit_equalities(self,A,c,f,e,limits,li,lf,le,C,F,E,lF,lE,eq):
        """The parsed digits A,c,f,e agree with the intended A*,C,F,E."""
        i=index(A,self.d)
        left=pair_code(self.h,c,i)
        right=pair_code(self.h,C,self.i)
        u=pair_code(self.L,left,f)
        v=pair_code(self.L,right,F)
        eq1,flipbit=split_digit(self.p2,u,v,e,E,le,lE,eq)
        eq2,test=split_digit(self.pL,left,right,f,F,lf,lF,eq1)
        code,where=split_digit(self.pH,c,C,i,self.i,li,self.inside,eq2)
        row=self.same_triple(A,self.A,limits,self.limits,where)
        return row,code,test,flipbit

    def choose_row(self,A):
        view=copy(self)
        view.A=A
        view.i=index(A,self.d)
        return view

    def outcome(self,f,word):
        z=V(7104)
        return Bex(z,self.X,AND(word(z),self.accepts(f,z)))

    def on_table(self,A,c,f,k,x):
        view=self.choose_row(A)
        return self.outcome(f,lambda z:view.test_word(c,x,k,z))

    def direct_test(self,f,x,flipped):
        return self.outcome(f,lambda z:self.generated(x,z,flipped))

    def parse(self):
        A=vs(7105,3)
        c,f,e,k=vs(7108,4)
        args=[(a,self.d) for a in A]+[(c,self.bound),(f,self.L),(e,self.two),(k,self.two)]
        return A,c,f,e,k,args

    def orient(self,second,e,k):
        return EQ(add(e,k),W.O) if second else EQ(e,k)

    def ask(self,h,x,second):
        # The input bit selects the first or second half of the pair.
        # The orientation digit swaps them. Neither the seed nor beta is read.
        A,c,f,e,k,args=self.parse()
        return some(args,conj(LT(index(A,self.d),self.h),EQ(self.digits(A,c,f,e),h),
                              self.orient(second,e,k),self.on_table(A,c,f,k,x)))

    def boolean(self,flag):
        return (W.O,next_gt(W.O)) if flag else (W.Z,at(D.zgt,W.O))

    def decode(self,C,F,lc,lF,reverse_order,x,second):
        E,lE=self.boolean(reverse_order)
        K,lK=self.boolean(second != reverse_order)
        h=self.key(C,F,E)
        ask=self.ask(h,x,second)
        true=self.on_table(self.A,C,F,K,x)
        A,c,f,e,k,args=self.parse()
        relation=self.b.norm(add(E,K),W.O) if second else refl(E)
        witnesses=list(zip(self.A,self.limits))+[(C,lc),(F,lF),(E,lE),(K,lK)]
        data=pack(self.inside,refl(h),relation,hyp(true))
        backward=put(ask,witnesses,data)
        def read(*proofs):
            limits=list(proofs[:3])
            _,lf,le,_,entry=proofs[3:]
            li,eq,orientation,yes=split(entry,4)
            rows,code,test,sign=self.digit_equalities(A,c,f,e,limits,li,lf,le,C,F,E,lF,lE,eq)
            if second:
                match=combine(lift(flip(sign),lambda r:add(r,k)),orientation,flip(relation))
                bit=cancel_left(match,k,K)
            else:
                bit=trans(flip(orientation),sign)
            hit=rw(bit,lambda q:self.on_table(A,c,f,q,x),yes)
            hit=rw(test,lambda r:self.on_table(A,c,r,K,x),hit)
            hit=rw(code,lambda u:self.on_table(A,u,F,K,x),hit)
            for i,ident in enumerate(rows):
                hit=rw(ident,lambda y:self.on_table([*self.A[:i],y,*A[i+1:]],C,F,K,x),hit)
            return check(true,hit)
        forward=wrap_ex(hyp(ask),[t for t,_ in args],read)
        return pair(intro(ask,forward),intro(true,backward))

    def passed(self,c,f,k,x,spec,flipped):
        """Pass a word-graph equivalence through the bounded test."""
        z=V(7104)
        lz=hyp(LT(z,self.X))
        forward,back=split(inst(spec,z,lz))
        table=self.on_table(self.A,c,f,k,x)
        direct=self.direct_test(f,x,flipped)
        def way(source,target,proof):
            def hit(lz,entry):
                word,test=split(entry)
                return give(target,z,lz,pair(use(cut(lz,proof),word),test))
            return intro(source,get(hyp(source),z,hit))
        return pair(way(table,direct,forward),way(direct,table,back))

    def status(self,ask,beta):
        """Prove an equivalence when both formulas hold."""
        return pair(intro(ask.f,beta),intro(beta.f,ask))

    def absent(self,ask,beta):
        return negated(self.status(ask,beta))

    def correct(self,h,x,second):
        answer=self.ask(h,x,second)
        prediction=answer if second else -answer
        return iff(prediction,self.beta(x))

    def compare(self,c,f,x,swap):
        h=self.key(c,f,self.boolean(swap)[0])
        return address_pair(self.direct_test(f,x,swap),-self.direct_test(f,x,not swap),
                            self.correct(h,x,False),self.correct(h,x,True))

    def at_input(self,c,f,x,lc,lf,answers):
        lx=hyp(LT(x,self.U))
        beta=self.beta(x)
        yes=refl(W.O)
        no=prove_by_contra(EQ(W.Z,W.O),L(hyp(EQ(W.Z,W.O)),pa(6)),pa(15,W.O))
        words=inst(answers,x,lx)
        decoding={(a,b):self.decode(c,f,lc,lf,a,x,b) for a in (False,True) for b in (False,True)}
        def chosen(positive,value):
            # For each of the two test inputs, use either G or its flip.
            def link(flag):
                bit,lb=self.boolean(flag)
                other=flag!=positive
                target=self.beta(x)
                if other:target=-target
                argument=self.status(yes,value) if flag else self.absent(no,value)
                check(iff(EQ(bit,W.O),target),argument)
                z=V(2013)
                lz=hyp(LT(z,self.X))
                point=many(words,(bit,lb),(z,lz))
                spec=use(proj(point,1 if other else 0),argument)
                return self.passed(c,f,bit,x,intro_all([(z,self.X)],spec),other)
            tests={flag:link(flag) for flag in (False,True)}
            def orientation(swap):
                def to_source(b):
                    return together(decoding[swap,b],tests[b!=swap])
                actual=to_source(positive)
                altered=to_source(not positive)
                src=self.direct_test(f,x,swap)
                dst=self.direct_test(f,x,not swap)
                hit=use(proj(actual,1),hyp(src))
                miss=use(proj(negated(altered),1),hyp(-dst))
                # If beta=1 the chosen test is A_1. If beta=0 the roles
                # of the two correctness bits are reversed.
                left0=self.status(hit,value) if positive else self.absent(hit,value)
                right0=self.status(miss,value) if positive else self.absent(miss,value)
                both=pair(intro(src,left0),intro(-dst,right0))
                goal=self.compare(c,f,x,swap)
                _,direct,cross=W.expr[goal]
                return check(goal,ors(both,direct if positive else cross,not positive))
            return pair(orientation(False),orientation(True))
        return decide(beta,lambda v:chosen(True,v),lambda v:chosen(False,v))

    def select(self):
        c,f,x=vs(7112,3)
        def clauses(c,f):
            low=LT(self.key(c,f,W.Z),self.capacity)
            high=LT(self.key(c,f,W.O),self.capacity)
            every_x=Ball(x,self.U,AND(self.compare(c,f,x,False),self.compare(c,f,x,True)))
            return conj(low,high,every_x)
        goal=Bex(c,self.bound,Ball(f,self.L,clauses(c,f)))
        def ready(lc,proof):
            lf=hyp(LT(f,self.L))
            here=self.at_input(c,f,x,lc,lf,proof)
            low=self.small(lc,lf,self.boolean(False)[1])
            high=self.small(lc,lf,self.boolean(True)[1])
            item=pack(low,high,intro_all([(x,self.U)],here))
            return give(goal,c,lc,intro_all([(f,self.L)],item))
        proof=get(self.agree(),c,ready)
        px,log=split(proj(self.topX,0))
        return cut(px,cut(log,proof))

    def theorem(self):
        return close(self.symbols,self.conditions,pack(self.real,self.all_inputs(),self.select()))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    root=Path(directory)
    design=specialize.copy('design',R,directory=root)
    obj=Tests(root/'capacity.lk',design)
    finish(obj.theorem())


if __name__=='__main__':prove(*sys.argv[1:])
