"""Specialize the dyadic row code to the two actual reader sizes."""
from reader_sizes import *
from edit_code import EditCode


class Capacity:
    def __init__(self,g):
        self.g,self.b=g,g.b


    def lemma(self,bounds=False,short_length=False,history=False):
        b,g=self.b,self.g
        h,H0,X,U=vs(2987,4)
        w=V(2991)
        T=sizes(H0,U,w)[2]
        brief=add(suc(twice(w)),T)
        ph,pl,top,match,paid,wide,width=gs=given([LT(W.Z,h),b.place(h,H0),b.place(H0,X),
            EQ(sq(cube(U)),H0),LE(fourth(mul(num(8),w)),U),LE(mul(num(64),w),H0),EQ(mul(num(12),h),w)])
        sizes0=ReaderSizes(g)
        codes=squares(X,4)
        d=mul(num(16),H0)
        high=sizes0.power(H0,X,top,4)
        high=rw(b.norm(squaresum(H0),d),lambda t:b.place(t,codes),high)
        long=sizes0.many(h,H0,pl,4)
        n=suc(suc(suc(suc(h))))
        long=rw(b.norm(sixteen(H0),d),lambda x:b.place(n,x),long)
        pw=H(width,product(positive_num(12),ph))
        pH=parts(pl,[0,0])
        last=b.derive(mul(num(8),suc(n)),H0,wide,P.scale(num(64),same_le(width)),P.scale(num(40),one_le(ph)),
                      P.scale(num(720),pa(5,h)))
        space=b.derive(suc(H0),d,one_le(pH),P.scale(num(14),pa(5,H0)))
        slack=lt_le(next_gt(H0),space)
        col_room=le_lt(last,slack)
        # w >= h+1 and T >= w, so b*(h+1) <= 4*T*w <= U^3 <= H.
        enough=b.derive(mul(num(4),fourth(w)),U,paid,P.scale(num(4092),pa(5,fourth(w))))
        pu=lt_le(product(positive_num(4),product(product(pw,pw),product(pw,pw))),enough)
        more=right(match,D.factor(product(product(pu,pu),pu),cube(U)))
        growth=le_le(b.adj(P.scale(sq(U),enough),mul(num(4),mul(T,w)),cube(U)),more)
        low=b.adj(D.factor(product(product(pu,pu),product(pw,pw)),w),w,T)
        bits=b.derive(brief,mul(num(4),T),P.scale(num(3),low),one_le(pw))
        slots=b.derive(suc(h),w,same_le(width),one_le(ph),P.scale(num(10),pa(5,h)))
        room=b.adj(mul_le(bits,slots),mul(brief,suc(h)),mul(num(4),mul(T,w)))
        positive=le_lt(pa(5,T),add_pos_left(T,at(D.zgt,twice(w))))
        positive=H(pa(3,T,suc(twice(w))),positive)
        if history:
            # There are at most U^3 stages, each needing at most U^3 bits.
            big=mul(num(4),mul(T,w))
            ceiling=b.adj(P.scale(sq(U),enough),big,cube(U))
            count=b.adj(D.factor(product(positive_num(4),pw),T),T,big)
            whole=mul_le(le_le(room,ceiling),le_le(count,ceiling))
            return close([h,H0,X,U,w],gs,le_lt(right(match,whole),slack))
        if short_length:return close([h,H0,X,U,w],gs,le_le(room,growth))
        short_room=le_lt(le_le(room,growth),slack)
        if bounds:
            facts=pack(long,positive_num(8),high,col_room,pl,positive,short_room,pa(12,num(8),H0))
            return close([h,H0,X,U,w],gs,facts)
        store=EditCode(g).theorem()
        column=law(store,n,d,num(8),d,codes,long,positive_num(8),high,col_room)
        short=law(store,h,H0,brief,d,codes,pl,positive,high,short_room)
        return close([h,H0,X,U,w],gs,pair(column,short))


def squaresum(x):
    for _ in range(4):x=twice(x)
    return x


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(Capacity(Growth(b)).lemma())


if __name__=='__main__':prove(*sys.argv[1:])
