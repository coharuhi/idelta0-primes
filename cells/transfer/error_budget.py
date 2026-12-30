"""Error, isolation and seed-length budgets at one common scale."""
from stage_count import *


def sizes(H0,U,w):
    p=fourth(H0)
    N=mul(sq(H0),p)
    T=prod(sq(U),sq(w),w)
    err=twice(mul(N,cube(U)))
    E0=add(four0(mul(T,err)),twice(err))
    return p,N,T,err,E0


class Budget:
    def __init__(self,b):
        self.b=b

    def prove(self):
        H0,U,w=vs(2864,3)
        p,N,T,err,E0=sizes(H0,U,w)
        P0=sq(p)
        b=self.b
        pw,eq,paid,wide=given([LT(W.Z,w),EQ(sq(cube(U)),H0),
                    LE(fourth(mul(num(8),w)),U),LE(mul(num(64),w),H0)])
        def cover(c):
            # c <= 4096. Keep the numerical identity separate from
            # applications at the composite width.
            return b.derive(mul(num(c),fourth(w)),U,paid,
                            P.scale(num(4096-c),pa(5,fourth(w))))
        cost=cover(24)
        pos4=product(product(pw,pw),product(pw,pw))
        bound=b.adj(P.scale(num(24),one_le(pos4)),num(24),mul(num(24),fourth(w)))
        two=le_le(b.derive(num(2),mul(num(24),fourth(w)),bound,pa(5,num(22))),cost)
        pu=lt_le(positive_num(2),two)
        pu2=product(pu,pu)
        pu3=product(pu2,pu)
        ph=H(eq,product(pu3,pu3))
        pp=product(product(ph,ph),product(ph,ph))
        small=le_le(D.factor(pu2,U),D.factor(pu3,cube(U)))
        uH=right(eq,small)
        pH=le_le(D.factor(ph,H0),D.factor(product(ph,ph),sq(H0)))
        Hp=le_le(uH,pH)
        pP=product(pp,pp)
        # 2*T <= U^3 <= H, leaving room for the description of a short row.
        mid=b.adj(D.factor(pw,cube(w)),cube(w),fourth(w))
        big=b.derive(twice(cube(w)),U,cost,P.scale(num(2),mid),P.scale(num(22),pa(5,fourth(w))))
        short=right(eq,le_le(b.adj(P.scale(sq(U),big),twice(T),cube(U)),D.factor(pu3,cube(U))))
        bits=add(suc(twice(w)),T)
        enough=b.derive(mul(num(2),suc(bits)),mul(num(2),H0),short,wide,
                        P.scale(num(4),one_le(pw)),P.scale(num(56),pa(5,w)))
        fits=lt_le(next_gt(bits),cancel_times(positive_num(2),enough))
        positive=product(product(pu2,product(pw,pw)),pw)
        total=b.derive(E0,mul(num(6),mul(T,err)),P.scale(twice(err),one_le(positive)))
        used=b.adj(P.scale(twice(mul(w,H0)),total),twice(prod(w,H0,E0)),
                   prod(num(24),fourth(w),H0,N,sq(U),cube(U)))
        top=mul(prod(H0,N),sq(cube(U)))
        paid0=b.adj(P.scale(prod(H0,N,sq(U),cube(U)),cost),D.data(used)[0],top)
        full=trans(lift(eq,lambda t:mul(prod(H0,N),t)),b.norm(mul(prod(H0,N),H0),P0))
        drift=le_le(used,right(full,paid0))
        # The isolation threshold has square exactly four times p*P*H.
        mass=prod(p,P0,H0)
        factor=mul(four0(sq(N)),sq(cube(U)))
        identity=combine(b.norm(sq(err),factor),lift(eq,lambda v:mul(four0(sq(N)),v)),
                         b.norm(mul(four0(sq(N)),H0),four0(mass)))
        main=product(product(pp,pP),ph)
        isolate=H(flip(identity),add_pos_left(twice(mass),twice_pos(main)))
        # A quadratic bound for the selector code.
        before=b.adj(P.scale(sq(U),two),twice(sq(U)),cube(U))
        enough=le_le(D.plus_l(sq(U),one_le(pu2)),before)
        square=right(eq,mul_le(enough,enough))
        fit=b.adj(P.scale(p,mul_le(uH,uH)),mul(p,sq(U)),N)
        big0=right(pa(12,cube(U),N),D.factor(pu3,N))
        allowance=le_le(fit,le_le(big0,D.in_sum(mul(N,cube(U)),mul(N,cube(U)))))
        return close([H0,U,w],[pw,eq,paid,wide],pack(drift,isolate,allowance,square,short,
                           le_le(two,Hp),pH,ph,pu,positive,fits,le_le(two,uH)))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(Budget(b).prove())


if __name__=='__main__':prove(*sys.argv[1:])
