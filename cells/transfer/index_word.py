"""Existence and uniqueness of the block specified by the higher digits."""
from place_products import *
from triple import split_digit


class Blocks:
    def __init__(self,w,bits,J,Q,top):
        self.w,self.bits,self.J,self.Q=w,bits,J,Q
        self.s,self.r=w.s,w.layout.r
        self.C=w.s.b
        self.full=Places(self.C,Q,mul(J,self.r),top)

    def value(self,j,y,i,a):return self.w.val(y,self.w.at(suc(add(j,i)),a))
    def index(self,i,a):return add(mul(i,self.r),a)

    def bit(self,N,b,i):return self.s.bits.bit(N,b,i)

    def block(self,j,y,b):
        a,i=vs(7701,2)
        same=iff(self.bit(self.Q,b,self.index(i,a)),self.value(j,y,i,a))
        return Ball(i,self.J,IF(LT(add(j,i),self.J),Ball(a,self.r,same)))

    def code(self,j,y,m,n):
        i,a=vs(7956,2)
        entry=AND(EQ(n,self.index(i,a)),self.value(j,y,i,a))
        return some([(i,m),(a,self.r)],entry)

    def offset(self,i,m,a,li,la):
        r=self.r
        moves=P.scale(r,D.discard(i,m,li))
        bound=self.C.adj(moves,add(mul(i,r),r),mul(m,r))
        return lt_le(D.add_l(mul(i,r),la),bound)

    def decode(self,j,y,m,i,a,li,la):
        u,d=vs(7958,2)
        n=self.index(i,a)
        code=self.code(j,y,m,n)
        value=self.value(j,y,i,a)
        def witness(lu,ld,body):
            eq,bit=split(body)
            low=pa(12,i,self.r)
            high=pa(12,u,self.r)
            same=combine(lift(flip(low),lambda z:add(z,a)),eq,lift(high,lambda z:add(z,d)))
            pos=le_lt(pa(5,a),la)
            left0,right0=split_digit(pos,i,u,a,d,la,ld,same)
            hit=rw(flip(left0),lambda z:self.value(j,y,z,d),bit)
            return rw(flip(right0),lambda z:self.value(j,y,i,z),hit)
        forward=wrap_ex(hyp(code),[u,d],witness)
        back=put(code,[(i,li),(a,la)],pair(refl(n),hyp(value)))
        return pair(intro(code,forward),intro(value,back))

    def redefine(self,U,place,factors,le):
        # The same binary place can be looked up below U or below Q.
        b,n,p=vs(7960,3)
        ln=hyp(LT(n,place.w))
        def at_p(lp,data):
            pl=proj(data,0)
            first=self.full.digits(self.s.bits,self.bits,b,p,n,lt_le(lp,le),pl)
            second=place.digits(self.s.bits,self.bits,b,p,n,lp,pl)
            return together(first,reverse(second))
        return gen(b,intro_all([(n,place.w)],get(inst(factors,n,ln),p,at_p)))

    def equivalence(self,j,y,m,U,tail,relabel):
        i,a=vs(7702,1)+[V(7701)]
        b,n=V(7963),V(1915)
        r=self.r
        length=mul(m,r)
        C=self.C
        code=Ball(n,length,iff(self.bit(U,b,n),self.code(j,y,m,n)))
        block=self.block(j,y,b)
        li,valid,la=given([LT(i,self.J),LT(add(j,i),self.J),LT(a,r)])
        wrong=hyp(LE(m,i))
        small=prove_by_contra(wrong.f,H(flip(tail),valid),D.plus_l(j,wrong))
        ind=self.index(i,a)
        low=self.offset(i,m,a,small,la)
        first=inst(at(relabel,b),ind,low)
        bit=together(first,together(inst(hyp(code),ind,low),self.decode(j,y,m,i,a,small,la)))
        result=intro_all([(i,self.J)],intro(valid.f,intro_all([(a,r)],bit)))
        ln=hyp(LT(n,length))
        _,pos=pos_product(le_lt(pa(5,n),ln),refl(length))
        def split_index(_,la,e):
            lower,_=D.under(r,n,pos,i,a,la,e)
            large=hyp(LE(m,i))
            less=prove_by_contra(large.f,H(pa(12,m,r),ln),le_le(D.times_l(pos,large),lower))
            within=H(tail,D.add_l(j,less))
            below=le_lt(right(pa(3,i,j),D.in_sum(i,j)),within)
            raw=inst(use(inst(hyp(block),i,below),within),a,la)
            eq=trans(e,lift(pa(12,r,i),lambda k:add(k,a)))
            point=inst(at(relabel,b),ind,L(eq,ln))
            trial=together(reverse(point),together(raw,reverse(self.decode(j,y,m,i,a,less,la))))
            return rw(flip(eq),lambda z:iff(self.bit(U,b,z),self.code(j,y,m,z)),trial)
        got=wrap_ex(at(use(at(D.div,r),pos),n),[i,a],split_index)
        converse=intro_all([(n,length)],got)
        return gen(b,pair(intro(code,result),intro(block,converse)))

    def at_stage(self,j,y,m,t,U):
        b,c=vs(7964,2)
        Q=self.Q
        n=mul(m,self.r)
        tail,power,top,all0=given([EQ(add(j,m),self.J),self.C.place(mul(j,self.r),t),
                                   self.C.place(n,U),EQ(Q,mul(t,U))])
        pos=parts(power,[0,0])
        le=right(flip(all0),D.factor(pos,U))
        small=Places(self.C,U,n,top)
        separate=self.s.bits.separate(U,n,top)
        encoded=self.s.encode(U,n,top,separate,lambda z:self.code(j,y,m,z),*vs(7966,4))
        self.bits.use_binary()
        relabel=self.redefine(U,small,small.factors(),le)
        equiv=self.equivalence(j,y,m,U,tail,relabel)
        def unique(v):
            return Ball(c,Q,chain(LT(mul(c,t),Q),self.block(j,y,c),EQ(v,c)))
        target=Bex(b,Q,conj(LT(mul(b,t),Q),self.block(j,y,b),unique(b)))
        def witness(lb,data):
            match,only=split(data)
            width=H(flip(all0),L(pa(12,t,b),D.mul_l(pos,lb)))
            block=use(proj(at(equiv,b),0),match)
            high,other=given([LT(mul(c,t),Q),self.block(j,y,c)])
            wrong=hyp(LE(U,c))
            below=prove_by_contra(wrong.f,H(all0,L(pa(12,c,t),high)),D.times_l(pos,wrong))
            same=use(inst(only,c,below),use(proj(at(equiv,c),1),other))
            last=intro_all([(c,Q)],intros([high.f,other.f],same))
            return give(target,b,lt_le(lb,le),pack(width,block,last))
        result=get(encoded,b,witness)
        return close([j,y,m,t,U],[tail,power,top,all0],result)

    def lemma(self):return self.at_stage(*vs(7970,5))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    J,Q=V(4902),V(7664)
    w=Ordered(s,V(7449),False)
    top=hyp(s.b.place(mul(J,w.layout.r),Q))
    rule=Blocks(w,Bits(s.b),J,Q,top).lemma()
    finish(close([s.X,J,Q,w.pitch,w.layout.r],[top],rule))


if __name__=='__main__':prove(*sys.argv[1:])
