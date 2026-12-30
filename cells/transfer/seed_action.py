"""Identify the input XOR mask with the actual contents of a seed row."""
from ledger import *
from xor_shift import Bits, dy, pos_product, both_true, both_false


class Places:
    def __init__(self,b,U,w,top):
        self.b,self.U,self.w=b,U,w
        self.top=top

    def factors(self):
        """Each position below w gives a proper divisor of the top place."""
        i,s,r,j,p,q=vs(7310,6)
        U=self.U
        def located(s,j):
            return Bex(p,s,AND(self.b.place(j,p),Bex(q,suc(s),EQ(mul(p,q),s))))
        def inv(i):
            return Ball(s,suc(U),IF(self.b.place(i,s),Ball(j,i,located(s,j))))
        void=absurd(hyp(LT(j,W.Z)),pa(5,j),located(s,j))
        base=intro_all([(s,suc(U))],intro(self.b.place(W.Z,s),intro_all([(j,W.Z)],void)))
        now=hyp(self.b.place(suc(i),s))
        ps=parts(now,[0,0])
        def result(p,lp,pl,q,eq):
            pp,_=pos_product(ps,eq)
            bound=D.bounded_succ(right(eq,D.factor(pp,q)))
            quotient=Bex(V(7315),suc(s),EQ(mul(p,V(7315)),s))
            return give(located(s,j),p,lp,pair(pl,give(quotient,q,bound,eq)))
        def smaller(lr,proof):
            pl,e=split(proof)
            old=use(inst(hyp(inv(i)),r,lt_trans(lr,hyp(LT(s,suc(U))))),pl)
            def before(lj):
                def at_place(lp,data):
                    hit,quotient=split(data)
                    def lift_q(_,eq):
                        new=combine(pa(14,p,q,q),lift(eq,twice),flip(e))
                        return result(p,lt_trans(lp,lr),hit,twice(q),new)
                    return get(quotient,q,lift_q)
                return get(inst(old,j,lj),p,at_place)
            def last(eq):
                at_j=rw(flip(eq),lambda t:self.b.place(t,r),pl)
                twice_r=self.b.norm(mul(r,twice(W.O)),twice(r))
                return result(r,lr,at_j,twice(W.O),trans(twice_r,flip(e)))
            lj=hyp(LT(j,suc(i)))
            return intro_all([(j,suc(i))],with_le(D.from_succ(j,i,lj),before,last))
        step=get(law(self.b.prev,i,s,now),r,smaller)
        move=intro_all([(s,suc(U))],intro(now.f,step))
        main=induction(i,inv(i),base,move)
        return use(inst(at(main,self.w),U,next_gt(U)),self.top)

    def digits(self,radix,bits,x,p,j,lp,place):
        """The log-indexed digit at j is the quotient digit at p=2^j."""
        U=self.U
        u,q=vs(7316,2)
        left=radix.bit(U,x,j)
        right=bits.bit(x,p)
        def rebound(slot,goal):
            return get(slot,q,lambda l,ok:give(goal,q,l,ok))
        def unpack(_,data):
            given,slot=split(data)
            e=first_unique(u,p,given,place)
            raw=rw(e,lambda v:radix.slot(x,v,W.O),slot)
            return rebound(raw,right)
        low=get(hyp(left),u,unpack)
        high=give(left,p,lp,pair(place,rebound(hyp(right),radix.slot(x,p,W.O))))
        return check(iff(left,right),pair(intro(left,low),intro(right,high)))

    def translate(self,radix,bits):
        x,z,m,j,p,q=vs(7318,6)
        U=self.U
        paired=hyp(bits.xor(U,m,x,z))
        lj=hyp(LT(j,self.w))
        def at_p(lp,data):
            pl,fac=split(data)
            def val(a):return self.digits(radix,bits,a,p,j,lp,pl)
            first,second,mask=val(x),val(z),val(m)
            def applied(lq,eq):
                relation=use(many(paired,(p,lp),(q,lq)),eq)
                return together(rearrange(first,second),together(relation,negated(reverse(mask))))
            return get(fac,q,applied)
        point=get(inst(self.factors(),j,lj),p,at_p)
        return close([m,x,z],[paired],intro_all([(j,self.w)],point))


def rearrange(first,second):
    """Lift two equivalences to their biconditional."""
    a=-W.expr[proj(first,0).f][1]
    b=-W.expr[proj(second,0).f][1]
    c=W.expr[proj(first,0).f][2]
    d=W.expr[proj(second,0).f][2]
    low,high=iff(a,b),iff(c,d)
    up=together(together(reverse(first),hyp(low)),second)
    down=together(together(first,hyp(high)),reverse(second))
    return pair(intro(low,up),intro(high,down))

def reflect(f):return pair(intro(f,hyp(f)),intro(f,hyp(f)))


def known_left(f,g,truth):
    """Given the value of f, simplify f iff g."""
    eq=iff(f,g)
    if truth.f==f:
        return pair(intro(eq,use(proj(hyp(eq),0),truth)),intro(g,both_true(truth,hyp(g))))
    assert truth.f==-f
    no=cut(truth,contrapose(use(proj(hyp(eq),1),hyp(g)),g))
    assert no.f==-g
    return pair(intro(eq,no),intro(-g,both_false(truth,hyp(-g))))


def swap_last(x,z,b,proof):
    """From ((x iff z) iff b) derive ((x iff b) iff z)."""
    check(iff(iff(x,z),b),proof)
    def way(sign):
        left=known_left(x,z,sign)
        right=known_left(x,b,sign)
        other=together(reverse(proof),left)
        return together(right,other if sign.f==x else negated(other))
    return decide(x,way,way)


def grid(s,bit):
    """Use the same generator, reading the seed at (t,B(t))."""
    v=copy(s)
    v.patch=lambda B,x,t:bit(x,t,evaluate(B,t))
    return v


def masked(s):
    def bit(x,t,v):
        mask=AND(EQ(evaluate(s.A,t),v),s.entry(x,t))
        return iff(mask,-s.background(t,v))
    return grid(s,bit)


def lift_rows(s,x,t,z,proof):
    """Equal seed reads give the same output at each row."""
    j,u=V(1915),V(1916)
    v=j
    B=vs(1970,3)
    # proof is the equivalence of the two seed reads at row B and bit v.
    same=proof(B,v,hyp(LT(v,s.w)))
    def transfer(src,dst,x,z,step):
        initial=src.direct(j,x)
        dest=dst.direct(j,z)
        def one(l0,l1,l2,data):
            name,hit=split(data)
            def got(lu,info):
                match,yes=split(info)
                each=inst(match,v,hyp(LT(v,s.w)))
                cells=intro_all([(v,s.w)],together(each,step))
                for guard in (l0,l1,l2):cells=cut(guard,cells)
                new=give(dst.output(B,z),u,lu,pair(cells,yes))
                return put(dest,list(zip(B,[l0,l1,l2])),pair(name,new))
            return get(hit,u,got)
        return intro(initial,wrap_ex(hyp(initial),B,one))
    return pair(transfer(s,t,x,z,same),transfer(t,s,z,x,reverse(same)))


def lift_test(s,x,t,z,f,flipped,step):
    """Preserve both the possible flip and the final test."""
    j,w=V(1915),V(7104)
    if flipped:
        p,q=s.direct(j,x),t.direct(j,z)
        eq=EQ(s.i,j)
        def way(case):
            l=selected(eq,-p,p,case)
            r=selected(eq,-q,q,case)
            move=negated(step) if case.f==eq else step
            return together(together(l,move),reverse(r))
        step=decide(eq,way,way)
    def transfer(src,dst,x,z,move):
        a,b=src.direct_test(f,x,flipped),dst.direct_test(f,z,flipped)
        def one(lw,data):
            word,test=split(data)
            same=together(inst(word,j,hyp(LT(j,s.h))),move)
            output=intro_all([(j,s.h)],same)
            return give(b,w,lw,pair(output,test))
        return intro(a,get(hyp(a),w,one))
    return pair(transfer(s,t,x,z,step),transfer(t,s,z,x,reverse(step)))


class Action:
    def __init__(self,s,bits):
        self.s,self.bits=s,bits
        self.raw=masked(s)
        self.places=Places(s.b,s.U,s.w,s.top)
        self.translate=self.places.translate(s.bits,bits)

    def old(self,t):
        s=self.s
        return s.background(t,evaluate(s.A,t))

    def extract(self):
        s=self.s
        word=s.encode(s.U,s.w,s.top,s.separate,self.old,*vs(7324,4))
        self.bits.use_binary()
        return word

    def change(self,x,z,m,match,encoded):
        s=self.s
        paired=law(self.translate,m,x,z,match)
        def point(B,t,lt):
            eq=s.meet(B,t)
            value=evaluate(B,t)
            b=s.background(t,value)
            mask=AND(eq,s.entry(x,t))
            def agree(e):
                bit=inst(paired,t,lt)
                old=inst(encoded,t,lt)
                read=rw(e,lambda v:iff(s.entry(m,t),s.background(t,v)),old)
                new=swap_last(s.entry(x,t),s.entry(z,t),-b,together(bit,negated(read)))
                positive=pair(intro(mask,proj(hyp(mask),1)),
                              intro(s.entry(x,t),pair(e,hyp(s.entry(x,t)))))
                same=together(rearrange(positive,reflect(-b)),new)
                return together(same,reverse(selected(eq,s.entry(z,t),b,e)))
            def different(no):
                miss=prove_by_contra(mask,proj(hyp(mask),0),no)
                raw=known_left(mask,-b,miss)
                return together(raw,reverse(selected(eq,s.entry(z,t),b,no)))
            return decide(eq,agree,different)
        return lift_rows(self.raw,x,s,z,point)

    def lemma(self):
        """One mask works for all shifts, tests and both orientations."""
        s=self.s
        m,x,z,f=vs(7328,4)
        match=self.bits.xor(s.U,m,x,z)
        def compare(swap):
            return iff(self.raw.direct_test(f,x,swap),s.direct_test(f,z,swap))
        inside=A(f,AND(compare(False),compare(True)))
        goal=Bex(m,s.U,every([(x,s.U),(z,s.U)],IF(match,inside)))
        def got(lm,proof):
            encoded=proj(proof,0)
            step=self.change(x,z,m,hyp(match),encoded)
            pair0=pair(*[lift_test(self.raw,x,s,z,f,b,step) for b in (False,True)])
            all_tests=intro_all([(x,s.U),(z,s.U)],intro(match,gen(f,pair0)))
            return give(goal,m,lm,all_tests)
        return get(self.extract(),m,got)


class Permutation:
    """Existence by halving. Uniqueness by the indexed-digit separation proof."""
    def __init__(self,act):
        self.act,self.bits=act,act.bits
        self.s=act.s
        self.m,self.x,self.z,self.v=vs(7332,4)

    def exists(self,s,x):
        return Bex(self.z,s,self.bits.xor(s,self.m,x,self.z))

    def extend(self,s,r,e,power,large,lx,prior):
        x,z,m,b=self.x,self.z,self.m,self.bits
        n=twice(r)
        top=rw(flip(e),dy,power)
        pr,lr=b.halve(s,r,large,e)
        child=b.half(r,pr,top)
        lower=prior(r,lr,child)
        def half(u,lu,high,eq):
            def got(lz,proof):
                cases4=split(law(self.blocks,m,r,u,z,top,child,lu,lz,proof),4)
                def choose(mask,right):
                    moved=use(cases4[2*int(high)+int(right)],mask)
                    v=add(r,z) if right else z
                    hit=rw(eq,lambda t:b.xor(n,m,t,v),moved)
                    lt=D.add_l(r,lz) if right else lt_trans(lz,add_pos_left(r,pr))
                    return give(self.exists(n,x),v,lt,hit)
                return decide(b.bit(m,r),lambda p:choose(p,not high),lambda p:choose(p,high))
            return get(inst(lower,u,lu),z,got)
        def above(ge):
            def diff(u,eq):
                lt=H(flip(e),L(flip(eq),lx))
                geq=hyp(LE(r,u))
                lu=prove_by_contra(geq.f,lt,D.plus_l(r,geq))
                return half(u,lu,True,eq)
            from reward import difference
            return difference(ge,V(7336),diff)
        both=decide(LT(x,r),lambda l:half(x,l,False,refl(x)),above)
        return rw(e,lambda v:self.exists(v,x),both)

    def total(self,power):
        b,m,x=self.bits,self.m,self.x
        self.blocks=b.blocks()
        U=self.s.U
        i,s,r=vs(7337,3)
        def item(q):return IF(dy(q),Ball(x,q,self.exists(q,x)))
        def inv(i):return Ball(s,i,item(s))
        base=intro_all([(s,W.Z)],absurd(hyp(LT(s,W.Z)),pa(5,s),item(s)))
        below,pow_s,lx=given([LT(s,suc(i)),dy(s),LT(x,s)])
        def prior(r,lr,child):
            bound=lt_le(lr,D.from_succ(s,i,below))
            return use(inst(hyp(inv(i)),r,bound),child)
        def large(gt):
            def half(_,e):return self.extend(s,r,e,pow_s,gt,lx,prior)
            return get(b.split_length(s,pow_s,gt),r,half)
        def unit(e):
            small=H(flip(eq0(W.O)),H(flip(e),lx))
            zero=D.anti(D.from_succ(x,W.Z,small),pa(5,x))
            hit=rw(flip(zero),lambda t:b.xor(W.O,m,t,W.Z),b.unit(m))
            return rw(e,lambda v:self.exists(v,x),give(self.exists(W.O,x),W.Z,pa(6),hit))
        def absurd0(lt):
            return absurd(lt_le(lt,one_le(proj(pow_s,0))),pa(15,s),self.exists(s,x))
        row=tri(W.O,s,large,unit,absurd0)
        step=intro_all([(s,suc(i))],intro(pow_s.f,intro_all([(x,s)],row)))
        main=induction(i,inv(i),base,step)
        return use(inst(at(main,suc(U)),U,next_gt(U)),power)

    def symmetric(self,match):
        s,b,m,x,z=self.s,self.bits,self.m,self.x,self.z
        p,q=vs(7203,2)
        lp,lq,e=given([LT(p,s.U),LT(q,suc(s.U)),EQ(mul(p,q),s.U)])
        test=use(many(match,(p,lp),(q,lq)),e)
        a,c=b.bit(x,p),b.bit(z,p)
        same=pair(intro(iff(c,a),reverse(hyp(iff(c,a)))),intro(iff(a,c),reverse(hyp(iff(a,c)))))
        return intro_all([(p,s.U),(q,suc(s.U))],intro(e.f,together(same,test)))

    def lemma(self):
        from dyadic import Powers
        s,U=self.s,self.s.U
        m,x,z,v=self.m,self.x,self.z,self.v
        power=law(Powers(s.b).least(),s.w,U,s.top)
        ex=inst(self.total(power),x,hyp(LT(x,U)))
        match=self.bits.xor(U,m,x,z)
        reverse0=self.bits.xor(U,m,z,x)
        other=self.bits.xor(U,m,x,v)
        goal=Bex(z,U,conj(match,reverse0,Ball(v,U,IF(other,EQ(z,v)))))
        j=V(7088)
        def hit(lz,known):
            lj=hyp(LT(j,s.w))
            def evaluate_at(a,ok):
                row=law(self.act.translate,m,x,a,ok)
                return swap_last(s.entry(x,j),s.entry(a,j),-s.entry(m,j),inst(row,j,lj))
            step=together(reverse(evaluate_at(z,known)),evaluate_at(v,hyp(other)))
            agree=intro_all([(j,s.w)],step)
            same=use(many(s.separate,(z,lz),(v,hyp(LT(v,U)))),agree)
            alone=intro_all([(v,U)],intro(other,same))
            return give(goal,z,lz,pack(known,self.symmetric(known),alone))
        return gen(m,intro_all([(x,U)],get(ex,z,hit)))

def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=SliceTests(Path(directory))
    bits=Bits(s.b)
    act=Action(s,bits)
    proof=pair(Permutation(act).lemma(),act.lemma())
    finish(close([s.X,s.h,s.w,s.d,*s.A,s.seed,s.rule,s.testbase],[s.top],proof))


if __name__=='__main__':prove(*sys.argv[1:])
