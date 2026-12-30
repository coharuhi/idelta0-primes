"""Choose the number of stages and the padded width by division."""
from sixth import *
from endpoint import sixteen,three,four0


class Stages:
    def __init__(self,g):self.g,self.b=g,g.b

    def inputs(self,n,m,t,H0,X,r,w,pitch):
        return [self.b.place(m,t),LT(suc(n),twice(t)),self.b.place(H0,X),
                LE(mul(num(64),add(m,num(3))),H0),LE(num(64),r),
                EQ(w,mul(num(6),r)),EQ(pitch,mul(num(5),r)),LE(mul(num(64),w),H0)]

    def facts(self,n,H0,r,w,pitch,J,Q):
        return [self.b.place(mul(J,r),Q),LT(W.O,Q),LE(four0(n),Q),
                LT(sixteen(suc(three(J))),H0),LE(add(mul(J,pitch),w),H0),
                LE(mul(twice(suc(J)),suc(w)),fourth(H0))]

    def solve(self,n,m,t,H0,X,r,w,pitch):
        b,g=self.b,self.g
        gs=given(self.inputs(n,m,t,H0,X,r,w,pitch))
        low,above,top,budget,large,width,step,wide=gs
        pr=lt_le(positive_num(64),large)
        small=right(flip(width),D.factor(positive_num(6),r))
        pw=lt_le(pr,small)
        M=add(m,num(3))
        J0,Q,j,v=vs(2845,4)
        args=[(J0,suc(H0)),(Q,suc(X))]
        target=some(args,conj(*self.facts(n,H0,r,w,pitch,J0,Q)))
        # Six times the sum of input length and window width fits in H.
        limit=mul(num(6),add(M,w))
        extra=P.scale(num(52),pa(5,add(M,w)))
        both=b.derive(mul(num(2),limit),mul(num(2),H0),budget,wide,extra)
        space=cancel_times(positive_num(2),both)
        def divide(_,lv,eq):
            J=suc(j)
            length=mul(J,r)
            begin,end=D.under(r,M,pr,j,v,lv,eq)
            need=H(pa(12,r,J),end)
            cost=b.adj(D.add_r(begin,r),length,add(M,r))
            cap=le_le(cost,D.plus_l(M,small))
            strict=add_pos_left(add(M,w),product(positive_num(5),le_lt(pa(5,M),add_pos_left(M,pw))))
            strict=H(b.norm(D.data(strict)[1],limit),strict)
            fits=le_lt(cap,lt_le(strict,space))
            pay=b.adj(P.scale(J,large),mul(num(64),J),length)
            drift=b.derive(sixteen(suc(three(J))),mul(num(64),J),P.scale(num(16),pa(5,j)))
            drift=le_lt(le_le(drift,pay),fits)
            middle=plus_bounds(P.scale(num(5),cost),pa(15,w))
            budget0=b.adj(middle,add(mul(J,mul(num(5),r)),w),add(mul(num(5),add(M,r)),w))
            padded=b.derive(add(mul(num(5),add(M,r)),w),limit,P.scale(num(5),small),pa(5,M))
            room=le_le(le_le(budget0,padded),space)
            room=rw(flip(step),lambda u:LE(add(mul(J,u),w),H0),room)
            lj=le_lt(right(pa(12,r,J),D.factor(pr,J)),fits)
            lw=le_lt(right(pa(3,w,M),D.in_sum(w,M)),lt_le(strict,space))
            sqbound=mul_le(D.discard(J,H0,lj),D.discard(w,H0,lw))
            number=b.adj(P.scale(num(2),sqbound),mul(twice(suc(J)),suc(w)),twice(sq(H0)))
            lower=le_le(large,le_le(small,weak_lt(lw)))
            two=b.derive(num(2),H0,lower,pa(5,num(62)))
            hpos=lt_le(positive_num(2),two)
            cap0=le_le(two,D.factor(hpos,H0))
            count=le_le(number,b.adj(P.scale(sq(H0),cap0),twice(sq(H0)),fourth(H0)))
            def choose_width(lQ,found):
                pl=low
                i,u=m,t
                for _ in range(3):
                    pl=law(g.step,i,u,pl)
                    i,u=suc(i),twice(u)
                lt=L(b.norm(M,i),need)
                cover=g.monotone(i,length,u,Q,pl,found,weak_lt(lt))
                high=lt_le(twice_lt(twice_lt(above)),cover)
                one=le_lt(one_le(product(positive_num(4),at(D.zgt,n))),L(
                    b.norm(four0(suc(n)),mul(num(4),suc(n))),high))
                below=weak_lt(lt_trans(twice_lt(twice_lt(next_gt(n))),high))
                data=pack(found,one,below,drift,room,count)
                return put(target,[(J,lt_trans(lj,next_gt(H0))),(Q,lQ)],data)
            return get(law(g.products.locate(H0,X,top),length,weak_lt(fits)),Q,choose_width)
        return wrap_ex(at(use(at(D.div,r),pr),M),[j,v],divide)

    def lemma(self):
        args=vs(2849,8)
        return close(args,self.inputs(*args),self.solve(*args))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(Stages(Growth(b)).lemma())


if __name__=='__main__':prove(*sys.argv[1:])
