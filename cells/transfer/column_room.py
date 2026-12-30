"""One field digit per column per dyadic slot. Both the coefficient
vectors and the polynomial of their evaluated values fit into X^16."""
from edit_capacity import *


def next_slots(h):return suc(suc(suc(suc(h))))


class ColumnsRoom:
    def __init__(self,b):self.b=b

    def choose(self,H0,v,pH,pv,small):
        b=self.b
        n=mul(num(8),H0)
        m=mul(num(16),H0)
        c,q,r=vs(8180,3)
        def size(c):return mul(c,v)
        def facts(c):return conj(LT(W.Z,c),LE(n,size(c)),LT(size(c),m))
        answer=Bex(c,suc(suc(n)),facts(c))
        def parts0(lq,lr,eq):
            lo,hi=D.under(v,n,pv,q,r,lr,eq)
            cover=right(pa(12,v,suc(q)),weak_lt(hi))
            extra=b.adj(plus_bounds(lo,small),size(suc(q)),add(n,H0))
            strict=b.derive(suc(add(n,H0)),m,one_le(pH),P.scale(num(6),pa(5,H0)))
            room=le_lt(extra,lt_le(next_gt(add(n,H0)),strict))
            available=add_lt(lq,W.O)
            return give(answer,suc(q),available,pack(at(D.zgt,q),cover,room))
        return wrap_ex(at(use(at(D.div,v),pv),n),[q,r],parts0)

    def lemma(self):
        h,H0,U,w=vs(8183,4)
        b=self.b
        v=four0(h)
        ph,match,paid,width=gs=given([LT(W.Z,h),EQ(sq(cube(U)),H0),
                                         LE(fourth(mul(num(8),w)),U),EQ(mul(num(12),h),w)])
        pw=H(width,product(positive_num(12),ph))
        pv=twice_pos(twice_pos(ph))
        p8w=product(positive_num(8),pw)
        big=mul(num(8),w)
        start=le_le(D.factor(p8w,big),D.factor(product(p8w,p8w),sq(big)))
        top=le_le(start,paid)
        pu=lt_le(p8w,top)
        two=le_le(b.derive(num(2),big,P.scale(num(8),one_le(pw)),pa(5,num(6))),top)
        v_u=le_le(b.derive(v,big,P.scale(num(8),same_le(width)),P.scale(num(92),pa(5,h))),top)
        slots=le_le(b.derive(suc(next_slots(h)),big,P.scale(num(8),same_le(width)),
                             P.scale(num(5),one_le(ph)),P.scale(num(90),pa(5,h))),top)
        p2=product(pu,pu)
        p3=product(p2,pu)
        pH=H(match,product(p3,p3))
        tiny=right(match,b.adj(D.factor(p2,fourth(U)),fourth(U),sq(cube(U))))
        first=le_le(D.factor(pu,U),D.factor(p2,sq(U)))
        small=le_le(v_u,le_le(first,tiny))
        digits=le_le(mul_le(v_u,slots),le_le(D.factor(p2,sq(U)),tiny))
        allowance=b.adj(P.scale(sq(U),two),twice(sq(U)),cube(U))
        capacity=le_le(D.plus_l(sq(U),one_le(p2)),allowance)
        vector=le_le(b.adj(mul_le(v_u,capacity),mul(v,suc(sq(U))),fourth(U)),tiny)
        found=self.choose(H0,v,pH,pv,small)
        facts=pack(pv,small,digits,vector,found)
        return close([h,H0,U,w],gs,facts)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(ColumnsRoom(b).lemma())


if __name__=='__main__':prove(*sys.argv[1:])
