"""One choice for both missed-edit readers and the common code space."""
from error_budget import *


def reader_terms(H0,X,w,T,Y):
    p=fourth(H0)
    P0=sq(p)
    tests=sq(P0)
    long_size=squares(X,3)
    long_top=mul(num(16),H0)
    long_bits=mul(num(8),H0)
    short_size=mul(P0,twice(mul(tests,Y)))
    short_bits=add(suc(twice(w)),T)
    return long_size,long_top,long_bits,short_size,H0,short_bits


def origins(X):
    return mul(X,fourth(X)),mul(sq(X),fourth(X)),squares(X,4)


class ReaderSizes:
    def __init__(self,g):self.g,self.b=g,g.b

    def power(self,h,H0,pl,d):
        v=h
        for _ in range(d):
            pl=law(self.g.product,v,H0,pl,v,H0,pl)
            v,H0=twice(v),sq(H0)
        return pl

    def many(self,h,H0,pl,d):
        v=h
        for _ in range(d):
            pl=law(self.g.step,v,H0,pl)
            v,H0=suc(v),twice(H0)
        return pl

    def height(self,pos,H0):
        self.pos=[pos]
        for _ in range(4):self.pos.append(product(self.pos[-1],self.pos[-1]))
        self.tall=[D.factor(self.pos[i],squares(H0,i)) for i in range(4)]
        self.Hp=le_le(self.tall[0],self.tall[1])
        self.HP=le_le(self.Hp,self.tall[2])

    def domain(self,h,H0,w,pl,eq):
        b=self.b
        p=fourth(H0)
        power=self.power(h,H0,pl,2)
        ix=twice(twice(h))
        high=law(self.g.product,ix,p,power,twice(ix),sq(p),self.power(h,H0,pl,3))
        same=trans(b.norm(add(ix,twice(ix)),mul(num(12),h)),flip(eq))
        return rw(same,lambda n:b.place(n,mul(p,sq(p))),high)

    def lemma(self,zones=False,outputs=False):
        h,H0,X,w,T,Y,B0=vs(2880,7)
        b,g=self.b,self.g
        p=fourth(H0)
        P0=sq(p)
        tests=sq(P0)
        N,L,large,M,small,brief=reader_terms(H0,X,w,T,Y)
        base,grid,codes=origins(X)
        pl,top,width,seed,lb,two,fit,pt,pw=gs=given([
             b.place(h,H0),b.place(H0,X),EQ(w,mul(num(12),h)),b.place(T,Y),
             LT(B0,X),LE(num(2),H0),LT(brief,H0),LT(W.Z,T),LT(W.Z,w)])
        ph=parts(pl,[0,0])
        px=parts(top,[0,0])
        self.height(ph,H0)
        domain=self.domain(h,H0,w,pl,width)
        # 2 H^24 = 2 P * tests. The short reader appends the T seed bits.
        raw=self.power(w,mul(p,P0),domain,1)
        doubled=law(g.step,twice(w),sq(mul(p,P0)),raw)
        factor=twice(mul(P0,tests))
        form=b.norm(twice(sq(mul(p,P0))),factor)
        cap=rw(form,lambda n:b.place(suc(twice(w)),n),doubled)
        made=law(g.product,suc(twice(w)),factor,cap,T,Y,seed)
        short=rw(b.norm(mul(factor,Y),M),lambda z:b.place(brief,z),made)
        eight=self.power(H0,X,top,3)
        multiple=b.norm(twice(twice(twice(H0))),large)
        full=rw(multiple,lambda n:b.place(n,N),eight)
        last=self.many(h,H0,pl,4)
        limit=suc(suc(suc(suc(h))))
        smaller=rw(b.norm(sixteen(H0),L),lambda n:b.place(limit,n),last)
        dyadic=Powers(b).least()
        unit2=law(g.step,W.Z,W.O,g.unit)
        at_two=rw(b.norm(suc(W.Z),W.O),lambda n:b.place(n,num(2)),unit2)
        def numeric(z,v,i,k,value,high,positive,above,room):
            long0=g.monotone(W.O,i,num(2),z,at_two,value,one_le(positive))
            return [lt_le(next_gt(W.O),long0),lt_le(next_gt(W.O),above),
                    law(dyadic,k,v,high),law(dyadic,i,z,value),parts(value,[0,1]),room]
        big=product(positive_num(8),ph)
        long_lt=H(b.norm(twice(large),L),add_pos_left(large,big))
        ht=le_le(two,D.factor(positive_num(16),H0))
        first=numeric(N,L,large,limit,full,smaller,big,ht,long_lt)
        py=le_lt(pa(5,suc(twice(w))),add_pos_left(suc(twice(w)),pt))
        second=numeric(M,H0,brief,h,short,pl,py,two,fit)

        # The public addresses for the two sets of tables start at X^5
        # and X^6. The code bound X^16 also holds all reader states.
        le=le_lt(D.in_sum(suc(twice(w)),T),fit)
        amount=g.monotone(suc(twice(w)),H0,factor,X,cap,top,weak_lt(le))
        low=le_lt(right(pa(3,T,suc(twice(w))),D.in_sum(T,suc(twice(w)))),fit)
        yx=g.monotone(T,H0,Y,X,seed,top,weak_lt(low))
        prod0=mul(P0,tests)
        bound=le_le(D.in_sum(prod0,prod0),amount)
        pp,ptests=self.pos[3:5]
        table=le_le(D.factor(pp,tests),bound)
        field=le_le(right(pa(12,tests,P0),D.factor(ptests,P0)),bound)
        hx=le_le(self.HP,field)
        xx=le_le(two,hx)
        tx=le_le(D.discard(T,H0,low),hx)
        x2=product(px,px)
        x4=product(x2,x2)
        x8=product(x4,x4)
        x_to_two=D.factor(px,X)
        fifth=right(pa(12,fourth(X),X),D.factor(x4,X))
        to_grid=b.adj(P.scale(fourth(X),x_to_two),base,grid)
        to_N=b.adj(P.scale(fourth(X),D.factor(x2,sq(X))),grid,N)
        to_codes=D.factor(x8,N)
        final=le_le(to_N,to_codes)

        pair=le_le(b.adj(P.scale(twice(tests),self.HP),twice(mul(tests,H0)),factor),amount)
        public=mul(num(2),mul(tests,mul(H0,fourth(X))))
        public_bound=b.adj(P.scale(fourth(X),pair),public,base)
        size=le_le(public_bound,le_le(to_grid,final))
        bank=b.adj(mul_le(mul_le(weak_lt(lb),pa(15,X)),public_bound),
                   mul(mul(B0,X),public),mul(sq(X),base))
        bank=le_le(bank,b.adj(P.scale(grid,x_to_two),mul(sq(X),base),N))
        small_room=le_le(b.adj(P.scale(twice(tests),le_le(two,self.HP)),
                               mul(num(4),tests),factor),amount)
        span=mul(num(4),mul(tests,mul(Y,mul(Y,suc(T)))))
        short_room=b.adj(mul_le(small_room,mul_le(yx,mul_le(yx,tx))),span,fourth(X))
        room=le_le(short_room,D.factor(px,fourth(X)))
        tables=plus_bounds(pa(15,base),room)
        twice_base=b.adj(P.scale(base,xx),twice(base),grid)
        tables=le_le(tables,le_le(twice_base,final))
        fits=le_le(mul_le(table,yx),le_le(D.factor(x2,sq(X)),le_le(D.factor(x4,fourth(X)),to_codes)))
        small_size=pa(15,M)
        actual=le_le(pair,le_le(fifth,to_grid))
        lanes=le_le(plus_bounds(pa(15,grid),actual),b.adj(P.scale(grid,xx),twice(grid),mul(grid,X)))
        long_room=b.adj(mul_le(field,lanes),mul(P0,add(grid,twice(mul(tests,H0)))),N)
        extra=[]
        if zones:
            before=mul_le(le_le(self.tall[2],field),field)
            domain0=b.adj(before,mul(p,mul(p,p)),sq(X))
            enough=b.adj(D.factor(product(x2,px),sq(X)),sq(X),base)
            extra=[le_le(domain0,enough),le_le(plus_bounds(pa(15,base),room),twice_base)]
        if outputs:extra.extend([full,short,ph])
        proof=pack(*first,*second,domain,size,bank,tables,fits,small_size,le_le(long_room,to_codes),*extra)
        return close([h,H0,X,w,T,Y,B0],gs,proof)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(ReaderSizes(Growth(b)).lemma())


if __name__=='__main__':prove(*sys.argv[1:])
