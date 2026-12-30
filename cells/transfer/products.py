"""An agreement of two projected products determines their low difference.
Use the remaining bits to label the possible multipliers.
"""
from mask_digit import *
from slots import only_first
from minimum import least
from reward import difference


def symmetric(x,y):
    lo,hi=iff(x,y),iff(y,x)
    return pair(intro(lo,reverse(hyp(lo))),intro(hi,reverse(hyp(hi))))


def cancel_common(x,y,z,proof):
    """Cancel the same bit from both parity expressions."""
    def value(p):
        small=together(reverse(known_left(x,y,p)),together(proof,known_left(x,z,p)))
        return small if p.f==x else negated(small)
    return decide(x,value,value)


def exchange(e,f,x,y,proof):
    """If e xor x = f xor y then (e iff f) iff (x iff y)."""
    check(iff(iff(e,x),iff(f,y)),proof)
    low,high=iff(e,f),iff(x,y)
    first=together(proof,rearrange(reverse(hyp(low)),reflect(y)))
    yes=cancel_common(e,x,y,first)
    second=together(reverse(symmetric(e,x)),together(proof,symmetric(f,y)))
    second=together(second,rearrange(reverse(hyp(high)),reflect(f)))
    no=cancel_common(x,e,f,second)
    return pair(intro(low,yes),intro(high,no))


class Products:
    def __init__(self,s,p,q,r,B,k,base,top_q,top_B):
        self.s,self.p,self.q,self.r=s,p,q,r
        self.B,self.k,self.base=B,k,base
        self.top_q,self.top_B=top_q,top_B

    def raw(self,a,u,v):return R(add(self.base,add(mul(a,self.p),u)),v)

    def product(self,a,u,v):
        z=V(2500)
        return AND(self.raw(a,u,v),-Bex(z,v,self.raw(a,u,z)))

    def defined(self):
        z,a,u=vs(2500,3)
        return every([(a,self.p),(u,self.p)],Bex(z,self.p,self.raw(a,u,z)))

    def field(self,v,i):return self.s.bits.bit(self.p,v,i)
    def digit(self,e,i):return self.s.bits.bit(self.q,e,i)

    def diff(self,x,y,i):return iff(self.field(x,i),self.field(y,i))

    def xor(self,e,x,i):return -iff(self.digit(e,i),self.field(x,i))

    def output(self,e,x,d):
        i=V(2503)
        return Ball(i,self.r,iff(self.digit(d,i),self.xor(e,x,i)))

    def read(self,a,e,u,d):
        x=V(2504)
        return Bex(x,self.p,AND(self.product(a,u,x),self.output(e,x,d)))

    def higher(self,x,y,i):return -self.diff(x,y,add(self.r,i))

    def label(self,a,b,u,v):
        x,y,i=vs(2505,3)
        same=iff(self.s.bits.bit(self.B,v,i),self.higher(x,y,i))
        data=conj(self.product(a,u,x),self.product(b,u,y),Ball(i,self.k,same))
        return some([(x,self.p),(y,self.p)],data)

    def cancel(self):
        a,b,u,v,x,y,z,w,i=vs(2508,9)
        same=Ball(i,add(self.r,self.k),iff(self.diff(x,y,i),self.diff(z,w,i)))
        data=chain(-EQ(a,b),self.product(a,u,x),self.product(b,u,y),
                   self.product(a,v,z),self.product(b,v,w),same,EQ(u,v))
        return every([(h,self.p) for h in (a,b,u,v,x,y,z,w)],data)

    def multiply(self,defined,a,la,u,lu,x,fn):
        total=many(defined,(a,la),(u,lu))
        return least(total,x,lambda lx,hit,no:fn(lx,pair(hit,no)))

    def prepare(self):
        self.sep=self.s.bits.separate(self.q,self.r,self.top_q)
        self.high_sep=self.s.bits.separate(self.B,self.k,self.top_B)

    def total(self,defined):
        a,u,e,x,d=vs(2517,5)
        la,lu=given([LT(a,self.p),LT(u,self.p)])
        goal=Bex(d,self.q,self.read(a,e,u,d))
        def known(lx,product):
            word=self.s.encode(self.q,self.r,self.top_q,self.sep,lambda i:self.xor(e,x,i),*vs(2522,4))
            def value(ld,pair0):
                i=V(2503)
                rule=inst(proj(pair0,0),i,hyp(LT(i,self.r)))
                bits=intro_all([(i,self.r)],rule)
                return give(goal,d,ld,give(self.read(a,e,u,d),x,lx,pair(product,bits)))
            return get(word,d,value)
        ready=self.multiply(defined,a,la,u,lu,x,known)
        return intro_all([(a,self.p),(u,self.p)],gen(e,ready))

    def available(self,defined):
        a,b,u,x,y,v=vs(2526,6)
        args=[(k,self.p) for k in (a,b,u)]
        la,lb,lu=given([LT(k,n) for k,n in args])
        goal=Bex(v,self.B,self.label(a,b,u,v))
        def first(lx,one):
            def second(ly,two):
                word=self.s.encode(self.B,self.k,self.top_B,self.high_sep,
                                   lambda i:self.higher(x,y,i),*vs(2532,4))
                def value(lv,pair0):
                    i=V(2507)
                    rule=inst(proj(pair0,0),i,hyp(LT(i,self.k)))
                    bits=intro_all([(i,self.k)],rule)
                    label=put(self.label(a,b,u,v),[(x,lx),(y,ly)],pack(one,two,bits))
                    return give(goal,v,lv,label)
                return get(word,v,value)
            return self.multiply(defined,b,lb,u,lu,y,second)
        return intro_all(args,self.multiply(defined,a,la,u,lu,x,first))

    def apply_read(self,a,e,u,d,x,prod,hit):
        y=V(2536)
        def witness(_,data):
            value,read0=split(data)
            same=only_first(y,x,value,prod)
            return rw(same,lambda z:self.output(e,z,d),read0)
        return get(hit,y,witness)

    def permutation(self):
        a,u,e,f,d,g,x=vs(2537,7)
        le,lf,ld,lg=given([LT(i,self.q) for i in (e,f,d,g)])
        one,two=given([self.read(a,e,u,d),self.read(a,f,u,g)])
        def first(lx,data):
            p,r=split(data)
            other=self.apply_read(a,f,u,g,x,p,two)
            i=V(7088)
            li=hyp(LT(i,self.r))
            left0,right0=inst(r,i,li),inst(other,i,li)
            eq=hyp(EQ(e,f))
            new=rw(eq,lambda z:self.output(z,x,d),r)
            same=together(inst(new,i,li),reverse(right0))
            unique=use(many(self.sep,(d,ld),(g,lg)),intro_all([(i,self.r)],same))
            match=hyp(EQ(d,g))
            r0=rw(match,lambda z:self.output(e,x,z),r)
            crossed=negated(together(reverse(inst(r0,i,li)),right0))
            bit=self.field(x,i)
            exchange0=exchange(self.digit(e,i),self.digit(f,i),bit,bit,crossed)
            bits=use(proj(exchange0,1),reflect(bit))
            original=use(many(self.sep,(e,le),(f,lf)),intro_all([(i,self.r)],bits))
            return pair(intro(eq.f,unique),intro(match.f,original))
        step=intros([one.f,two.f],get(one,x,first))
        return gens([a,u],intro_all([(v,self.q) for v in (e,f,d,g)],step))

    def low_difference(self,e,f,x,y,d,left0,right0,i,li):
        same=negated(together(reverse(inst(left0,i,li)),inst(right0,i,li)))
        return exchange(self.digit(e,i),self.digit(f,i),self.field(x,i),self.field(y,i),same)

    def charge(self,cancel):
        a,b,u,v,e,f,d,g,L0=vs(2544,9)
        x,y,z,w=vs(2553,4)
        args=[(k,self.p) for k in (a,b,u,v)]
        la,lb,lu,lv=given([LT(k,n) for k,n in args])
        hs=[-EQ(a,b),self.read(a,e,u,d),self.read(b,f,u,d),self.read(a,e,v,g),
            self.read(b,f,v,g),self.label(a,b,u,L0),self.label(a,b,v,L0)]
        ne,one,two,three,four,tag,other=given(hs)
        def first(lx,ly,data):
            A,B,before=split(data,3)
            r=self.apply_read(a,e,u,d,x,A,one)
            s=self.apply_read(b,f,u,d,y,B,two)
            def second(lz,lw,part):
                C,D0,after=split(part,3)
                t=self.apply_read(a,e,v,g,z,C,three)
                m=self.apply_read(b,f,v,g,w,D0,four)
                i,h=V(2516),V(2557)
                li=hyp(LT(i,add(self.r,self.k)))
                def early(less):
                    first0=self.low_difference(e,f,x,y,d,r,s,i,less)
                    second0=self.low_difference(e,f,z,w,g,t,m,i,less)
                    return together(reverse(first0),second0)
                def rest(large):
                    def known(j,eq):
                        big=hyp(LE(self.k,j))
                        small=prove_by_contra(big.f,L(flip(eq),li),D.plus_l(self.r,big))
                        higher=together(reverse(inst(before,j,small)),inst(after,j,small))
                        return rw(eq,lambda n:iff(self.diff(x,y,n),self.diff(z,w,n)),negated(higher))
                    return difference(large,h,known)
                agreement=intro_all([(i,add(self.r,self.k))],decide(LT(i,self.r),early,rest))
                rule=many(cancel,(a,la),(b,lb),(u,lu),(v,lv),(x,lx),(y,ly),(z,lz),(w,lw))
                return apply(rule,ne,A,B,C,D0,agreement)
            return wrap_ex(other,[z,w],second)
        result=wrap_ex(tag,[x,y],first)
        return intro_all(args,gens([e,f,d,g,L0],intros(hs,result)))

    def laws(self):
        defined,cancel=given([self.defined(),self.cancel()])
        self.prepare()
        return pack(self.total(defined),self.permutation(),self.available(defined),self.charge(cancel))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    p,q,r,B,k,base=vs(2558,6)
    top,digit=given([s.b.place(k,B),s.b.place(r,q)])
    f=Products(s,p,q,r,B,k,base,digit,top)
    guards=[digit,top,f.defined(),f.cancel()]
    finish(close([p,q,r,B,k,base],guards,f.laws()))


if __name__=='__main__':prove(*sys.argv[1:])
