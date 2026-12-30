"""One field-size estimate for isolation, using division in one variable."""
from roots import Roots
from isolate import *
from labels import fresh
from mask import Initial
from reading import move_index


class Geometric(Isolate):
    def prepare(self):
        super().prepare()
        self.factors=self.C.factors
        off=V(6725)
        self.accept=self.build('fresh multiplier labels',[off],self.ln,self.paid(off))

    def paid(self,off):return Indicator(self.C,lambda t:fresh(off,self.P,t))

    def tag(self,v,w,t):return fresh(self.agree_at(v,w),self.P,t)

    def requirements(self):
        p,P0,U=self.p,self.P,self.C.codes
        v,w,f,x,t,u=vs(6726,6)
        F=self.factors
        deg=F.at_degree(f,self.d)
        cover=Ball(x,p,IF(self.root(v,x),F.zero(f,x)))
        roots=Ball(v,U,Bex(f,U,AND(deg,cover)))
        def charge(a):return IF(matches(self.bit(v,a),self.bit(w,a)),self.tag(v,w,a))
        first=Ball(t,P0,charge(t))
        second=Ball(x,p,IF(-F.zero(f,x),Ball(u,p,charge(add(P0,add(mul(x,p),u))))))
        pair0=Bex(f,U,conj(deg,first,second))
        return given([roots,every([(v,U),(w,U)],chain(self.active(v),self.active(w),-EQ(v,w),pair0))])

    def few(self,f,lf,deg):
        return self.factors.limited(self.d,D.in_sum(self.d,self.factors.r),f,lf,deg)

    def repetition(self,reps,v,lv,i,li,dup,same,j):
        f,a,b=vs(6732,3)
        F=self.factors
        def choose(lf,data):
            deg,cover=split(data)
            hit=use(inst(cover,i,li),same)
            point=intro_all([(i,self.p)],intro(dup.f,hit))
            col=F.count(f)
            cmp=compare_rows(self.C,self.p,(self.rep(j),self.repeats(j)),(col,F.bit(f)),point)
            A=self.rep(j).given(self.p,a)
            small=self.few(f,lf,deg)
            def got(B):return le_le(take(cmp,A,B),take(small,B))
            return claim([A],read([(col,self.p,b)],got))
        return get(inst(reps,v,lv),f,choose)

    def block(self,x,lx,src,dst,raw,fresh0,root,before,after):
        # On the second copy of the positions, changing x to x+1
        # adds p entries. Only at a root may they all go unpaid.
        C,p,P0=self.C,self.p,self.P
        A,I=src
        B,J=dst
        u=V(6735)
        a,b=before
        def index(t):return add(P0,add(mul(x,p),t))
        def base(v):return add(P0,mul(v,p))
        def terms(t,m,n):
            return add(m,b[0]),add(add(n,a[0]),mul(t,root[0]))
        def first(xs):
            f=A.same(base(x),move_index(A,C.norm(index(W.Z),base(x)),xs[0]),a)
            g=B.same(base(x),move_index(B,C.norm(index(W.Z),base(x)),xs[1]),b)
            return C.derive(*terms(W.Z,xs[0][0],xs[1][0]),same_le(f),same_le(flip(g)))
        def advance(lu,prev,old,now):
            t=index(u)
            end=C.adj(P.scale(p,D.discard(x,p,lx)),add(mul(x,p),p),P0)
            lt=D.add_l(P0,lt_le(D.add_l(mul(x,p),lu),end))
            def step(i,j):
                eq=C.norm(index(suc(u)),suc(t))
                f=A.step(t,lt,move_index(A,eq,now[0]),old[0],i)
                g=B.step(t,lt,move_index(B,eq,now[1]),old[1],j)
                def hit(h):
                    e=use(proj(i[2],0),h)
                    if fresh0 is None:
                        return left(flip(e),right(pa(3,W.O,j[0]),D.in_sum(W.O,j[0])))
                    same=use(inst(raw,t,lt),h)
                    has=use(inst(fresh0,u,lu),same)
                    val=use(proj(j[2],0),has)
                    return left(flip(e),right(flip(pa(1,j[0])),same_le(flip(val))))
                def miss(no):
                    return left(flip(use(proj(i[2],1),no)),pa(5,add(j[0],root[0])))
                local=decide(I.pred(t),hit,miss)
                return C.derive(*terms(suc(u),now[0][0],now[1][0]),
                                prev,local,same_le(f),same_le(flip(g)))
            return I.pick(t,lambda i:J.pick(t,lambda j:step(i,j)))
        proof=fold(p,u,6736,lambda t:[(A,index(t)),(B,index(t))],terms,first,advance)
        e=C.norm(base(suc(x)),index(p))
        return take(proof,move_index(A,e,after[0]),move_index(B,e,after[1]))

    def comparisons(self,src,dst,raw,f,one,two):
        C,p,P0=self.C,self.p,self.P
        F=self.factors
        A,I=src
        B,J=dst
        count=F.count(f)
        small=D.in_sum(P0,P0)
        t,x=vs(6740,2)
        lt=hyp(LT(t,P0))
        eq=hyp(I.pred(t))
        good=use(inst(one,t,lt),use(inst(raw,t,lt_le(lt,small)),eq))
        point=intro_all([(t,P0)],intro(eq.f,good))
        short=compare_rows(C,P0,(Initial(A,small),I),(Initial(B,small),J),point)
        def base(z):return add(P0,mul(z,p))
        def terms(z,a,b,k):return a,add(b,mul(p,k))
        def first(xs):
            a,b,k=xs
            e=C.norm(base(W.Z),P0)
            start=take(short,move_index(A,e,a),move_index(B,e,b))
            return le_le(start,D.in_sum(b[0],mul(p,k[0])))
        def advance(lx,prev,old,now):
            def step(q):
                root=F.bit(f).value(x,q)
                bound=None if q.f==F.zero(f,x) else use(inst(two,x,lx),q)
                delta=self.block(x,lx,src,dst,raw,bound,root,old[:2],now[:2])
                inc=count.step(x,lx,now[2],old[2],root)
                return C.derive(*terms(suc(x),*[a[0] for a in now]),prev,delta,P.scale(p,same_le(flip(inc))))
            return decide(F.zero(f,x),step,step)
        rows=lambda a:[(A,base(a)),(B,base(a)),(count,a)]
        return fold(p,x,6742,rows,terms,first,advance)

    def agreement_bound(self,available,t,raw,agree,v,w,i,j):
        F=self.factors
        point=intro_all([(t,self.n)],intro(agree.f,raw))
        off=self.agree_at(v,w)
        A,I=self.same(i,j),self.equal(i,j)
        B,J=self.accept(off),self.paid(off)
        f,a,b,d,r=vs(6750,5)
        paid=intro_all([(r,self.n)],intro(J.pred(r),hyp(J.pred(r))))
        maximum=self.labels.bound(off,self.P,D.factor(self.C.high[2],self.P),self.n,B,J,paid)
        def got(lf,data):
            degree,one,two=split(data,3)
            small=self.few(f,lf,degree)
            proof=self.comparisons((A,I),(B,J),point,f,one,two)
            X=A.given(self.n,a)
            def end(Y,Z):
                compare=take(proof,X,Y,Z)
                return le_le(compare,plus_bounds(take(maximum,Y),P.scale(self.p,take(small,Z))))
            return claim([X],read([(B,self.n,b),(F.count(f),self.p,d)],end))
        return get(available,f,got)


def prove(C):
    C.codes=V(6409)
    F=C.factors=Roots(C,V(6101),V(6302))
    t=Geometric(C)
    args=[C.codes,t.o,t.d,t.bias,F.r,F.degree,F.zeros]
    return close(args,[t.two,t.small,t.gap,F.empty,F.factor],pair(t.present,t.isolate()))


if __name__=='__main__':export(prove,*sys.argv[1:])
