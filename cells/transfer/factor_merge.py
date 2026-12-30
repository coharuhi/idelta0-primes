"""Separate regular and exceptional coincidences of two representatives.
An exceptional field point costs at most p, regardless of the radix q.
"""
from packing import *
from roots import Roots
from labels import fresh,upper


class Occupied:
    """Read the number of used labels at each successive row address."""
    def __init__(self,labels,off,n):
        self.labels,self.off,self.n=labels,off,n
        t=V(6778)
        self.total=gen(t,at(self.col(t).total,n))

    def col(self,t):return self.labels.occ(self.off,t)

    def graph(self,t,x):return self.col(t).graph(self.n,x)

    def given(self,t,x):return self.col(t).given(self.n,x)

    def same(self,t,a,b):return self.col(t).same(self.n,a,b)


class Regular:
    def init_regular(self):
        # N bounds only the regular labels here.
        self.inputs.remove(self.price)
        self.price=hyp(LE(mul(self.q,self.N),self.P))
        self.low=hyp(LE(self.C.factors.d,self.C.H))
        self.inputs.extend([self.price,self.low])

    def regular_space(self,i,j):return self.pair_space(i,j)

    def regular_tag(self,i,j,s):return fresh(self.pair_space(i,j),self.N,s)

    def requirements(self):
        own,frequency,slots,_=super().requirements()
        F=self.C.factors
        i,j,f,x,u,t=vs(6780,6)
        b=add(mul(x,self.p),u)
        s=add(mul(b,self.q),t)
        mark=IF(self.agree(i,j).pred(s),self.regular_tag(i,j,s))
        ordinary=Ball(x,self.p,IF(-F.zero(f,x),every([(u,self.p),(t,self.q)],mark)))
        cover=Bex(f,F.U,AND(F.at_degree(f,F.d),ordinary))
        return own,frequency,slots,hyp(Ball(j,self.M,Ball(i,j,cover)))

    def digit_block(self,i,j,b,lb,one,regular,cost,A,B,first,last):
        """One increment at most for the entire q-block. It is charged
        to a new label unless this is an exceptional point.
        """
        C,q=self.C,self.q
        r,t=vs(6786,2)
        start=mul(b,q)
        limit=C.adj(P.scale(q,D.discard(b,self.P,lb)),add(start,q),self.S)
        a0,b0=first
        def terms(a,d,extra):
            return add(a,b0[0]),add(add(d,a0[0]),extra)
        def select(lr,data):
            _,only=split(data)
            def prop(u,a,d):
                return AND(LE(*terms(a,d,cost)),IF(LE(u,r),LE(*terms(a,d,W.Z))))
            def initial(xs):
                a,d=xs
                e=A.same(start,move_index(A,pa(1,start),a),a0)
                h=B.same(start,move_index(B,pa(1,start),d),b0)
                def choose(x):
                    return C.derive(*terms(a[0],d[0],x),same_le(e),same_le(flip(h)),pa(5,x))
                return pair(choose(cost),intro(LE(W.Z,r),choose(W.Z)))
            def advance(lt,prev,old,now):
                weak,tight=split(prev)
                s=add(start,t)
                ls=lt_le(D.add_l(start,lt),limit)
                move=C.norm(add(start,suc(t)),suc(s))
                a,d=now
                A1=move_index(A,move,a)
                B1=move_index(B,move,d)
                labels=self.labels
                args=B.off,self.N,self.ln,s
                plain=labels.gain(*args)
                inc=take(plain,old[1],B1)
                def change(p):
                    return same_le(A.step(s,ls,A1,old[0],self.agree(i,j).value(s,p)))
                def out(x):return terms(a[0],d[0],x)
                guard=hyp(LE(suc(t),r))
                def hit(p):
                    eq=use(inst(only,t,lt),proj(p,1))
                    before=use(tight,same_le(eq))
                    add1=change(p)
                    if regular is None:
                        paid=C.derive(*out(cost),before,add1,inc)
                    else:
                        v=V(6792)
                        def label(lv,data):
                            strong=labels.gain(*args,(v,lv,*split(data)))
                            return C.derive(*out(cost),before,add1,take(strong,old[1],B1))
                        paid=get(use(inst(regular,t,lt),p),v,label)
                    clash=H(flip(eq),lt_le(next_gt(t),guard))
                    impossible=absurd(clash,pa(15,t),LE(*out(W.Z)))
                    return pair(paid,intro(guard.f,impossible))
                def miss(p):
                    e=change(p)
                    keep=C.derive(*out(cost),weak,e,inc)
                    before=use(tight,weak_lt(lt_le(next_gt(t),guard)))
                    next0=C.derive(*out(W.Z),before,e,inc)
                    return pair(keep,intro(guard.f,next0))
                return decide(self.agree(i,j).pred(s),hit,miss)
            cols=lambda u:[(A,add(start,u)),(B,add(start,u))]
            rule=induct(q,t,6788,cols,prop,initial,advance)
            end=C.norm(mul(suc(b),q),add(start,q))
            return proj(take(rule,move_index(A,end,last[0]),move_index(B,end,last[1])),0)
        return get(one,r,select)

    def field_point(self,i,j,x,lx,choices,regular,cost,A,B,before,after):
        C,p,q=self.C,self.p,self.q
        u=V(6793)
        low=mul(x,p)
        limit=C.adj(P.scale(p,D.discard(x,p,lx)),add(low,p),self.P)
        def base(z):return mul(mul(z,p),q)
        def index(z):return mul(add(low,z),q)
        def terms(t,a,b):return add(a,before[1][0]),add(add(b,before[0][0]),mul(t,cost))
        def first(xs):
            e=C.norm(index(W.Z),base(x))
            e1=A.same(base(x),move_index(A,e,xs[0]),before[0])
            e2=B.same(base(x),move_index(B,e,xs[1]),before[1])
            return C.derive(*terms(W.Z,xs[0][0],xs[1][0]),same_le(e1),same_le(flip(e2)))
        def advance(lu,prev,old,now):
            b=add(low,u)
            lb=lt_le(D.add_l(low,lu),limit)
            one=inst(choices,b,lb)
            tickets=None if regular is None else inst(regular,u,lu)
            eq=C.norm(index(suc(u)),mul(suc(b),q))
            right0=move_index(A,eq,now[0]),move_index(B,eq,now[1])
            step=self.digit_block(i,j,b,lb,one,tickets,cost,A,B,old,right0)
            return C.derive(*terms(suc(u),now[0][0],now[1][0]),prev,step)
        rows=lambda t:[(A,index(t)),(B,index(t))]
        proof=fold(p,u,6794,rows,terms,first,advance)
        eq=C.norm(base(suc(x)),index(p))
        return take(proof,move_index(A,eq,after[0]),move_index(B,eq,after[1]))

    def geometry_bound(self,i,j,f,ordinary,choices,A,B):
        C,F,p,q=self.C,self.C.factors,self.p,self.q
        x=V(6798)
        count=F.count(f)
        def index(t):return mul(mul(t,p),q)
        def terms(t,a,b,r):return a,add(b,mul(p,r))
        def first(xs):
            a,b,r=xs
            eq=A.zero(move_index(A,C.norm(index(W.Z),W.Z),a))
            return left(flip(eq),pa(5,add(b[0],mul(p,r[0]))))
        def advance(lx,prev,old,now):
            def tick(root):
                paid=None if root.f==F.zero(f,x) else use(inst(ordinary,x,lx),root)
                bit0=F.bit(f).value(x,root)
                step=self.field_point(i,j,x,lx,choices,paid,bit0[0],A,B,old,now)
                eq=count.step(x,lx,now[2],old[2],bit0)
                return C.derive(*terms(suc(x),*[a[0] for a in now]),prev,step,P.scale(p,same_le(flip(eq))))
            return decide(F.zero(f,x),tick,tick)
        rows=lambda t:[(A,index(t)),(B,index(t)),(count,t)]
        return fold(p,x,6799,rows,terms,first,advance)

    def agreement(self,sep):
        C,F=self.C,self.C.factors
        i,j,x=vs(4310,3)
        f,b,r=vs(6805,3)
        li,lj=given([LT(i,j),LT(j,self.M)])
        choices=inst(self.frequency(),j,lj)
        off=self.regular_space(i,j)
        A,B=self.pair(i,j),Occupied(self.labels,off,self.N)
        X=A.given(self.S,x)
        max_b=upper(self.N,B.col(self.S),self.labels.indicator(off,self.S),self.ln)
        def chosen(lf,data):
            degree,regular=split(data)
            few=F.limited(F.d,D.in_sum(F.d,F.r),f,lf,degree)
            proof=self.geometry_bound(i,j,f,regular,choices,A,B)
            def result(Y,Z):
                top=le_le(take(few,Z),self.low)
                charge=plus_bounds(take(max_b,Y),P.scale(self.p,top))
                total=P.scale(self.q,le_le(take(proof,X,Y,Z),charge))
                return C.derive(mul(self.q,x),self.T,total,self.price)
            return read([(B,self.S,b),(F.count(f),self.p,r)],result)
        bound=get(many(sep,(j,lj),(i,li)),f,chosen)
        stats('separate regular and exceptional readings')
        pr=intro_all([(j,self.M),(i,j)],claim([X],bound))
        return check(self.conditions()[1].f,pr)


class RegularPacking(Regular,Packing):
    def __init__(self,C):
        C.codes=V(6409)
        C.factors=Roots(C,V(6101),V(6302))
        Packing.__init__(self,C)
        self.init_regular()


def prove(C):
    t=RegularPacking(C)
    F=C.factors
    args=[t.K,t.M,t.N,C.codes,F.d,F.r,F.degree,F.zeros]
    laws=[*t.inputs,F.empty,F.factor]
    return close(args,laws,pack(t.laws[0],t.laws[4],t.laws[6],t.theorem()))


if __name__=='__main__':export(prove,*sys.argv[1:])
