"""Prove the local transfer by inserting one representative at a time."""
from reward import *


class Board:
    def __init__(self,C,exact=False):
        self.C=C
        K,S,M,i,j,s=vs(4000,6)
        self.K,self.S,self.M=K,S,M
        self.q,self.p=sq(K),sq(sq(C.H))
        self.P=sq(self.p)
        self.U=prod(self.q,C.H,self.p)
        self.T=add(self.P,self.U)
        kp,kh,lm=given([LT(W.Z,K),LE(K,C.H),LE(M,C.below())])
        self.inputs=[kp,kh,lm]
        if exact:
            S=self.S=mul(self.P,self.q)
            through=le_le(mul_le(kh,kh),D.factor(C.high[1],sq(C.H)))
            ls=right(pa(12,self.P,self.p),P.scale(self.P,through))
        else:
            ls=hyp(LE(S,C.below()))
            self.inputs.insert(2,ls)
        self.ls,self.lm=ls,lm
        self.positive=product(kp,kp)
        C.height(mul_le(kh,kh),1)
        C.caps[M]=le_le(lm,C.room)
        self.pay=Reward(C,K)
        self.laws=[]
        def build(label,params,leng,weight,level=0):
            item=C.sum(label,params,leng,weight,level)
            self.laws.append(item)
            return C.family(item)
        self.build=build
        self.row=build('row',[s],lm,self.entry(s))
        self.deg=build('degree',[j],ls,self.column(j))
        self.pair=build('pair',[i,j],ls,self.agree(i,j))
        self.cross=build('cross',[i,j],ls,self.gated(i,j),1)
        self.score=build('score',[i],ls,self.reward(i),1)

    def entry(self,s):return Indicator(self.C,lambda i:self.C.edge(s,i))
    def column(self,j):return Indicator(self.C,lambda s:self.C.edge(s,j))
    def agree(self,i,j):return Indicator(self.C,lambda s:AND(self.C.edge(s,i),self.C.edge(s,j)))
    def gated(self,i,j):return GatedRow(self.C,self.row,self.M,i,j)
    def reward(self,i):return RowReward(self.C,self.row,self.pay,i)


    def empty(self,j):
        def local(s,lt,done):
            def ready(A):
                def run(p):
                    inc=self.gated(W.Z,j).value(s,p,A)
                    le=same_le(self.row(s).zero(A)) if p.f>0 else pa(15,W.Z)
                    return done([inc],le)
                return decide(self.C.edge(s,j),run,run)
            return read([(self.row(s),W.Z,V(4240))],ready)
        return linear(self.C,self.S,[self.cross(W.Z,j)],lambda x:(x,W.Z),local)

    def add_cross(self,i,j,li):
        """One new representative contributes at most its overlap with j."""
        def terms(x,y,z):return x,add(y,z)
        def local(s,lt,done):
            f,g=self.C.edge(s,i),self.C.edge(s,j)
            def ready(A,B):
                def gate(p):
                    X=self.gated(suc(i),j).value(s,p,B)
                    Y=self.gated(i,j).value(s,p,A)
                    def entry(r):
                        if p.f==g and r.f==f:both=pair(r,p)
                        else:
                            use0=0 if r.f==-f else 1
                            both=prove_by_contra(AND(f,g),proj(hyp(AND(f,g)),use0),r if use0==0 else p)
                        Z0=self.agree(i,j).value(s,both)
                        if p.f==g:
                            eq=self.row(s).step(i,li,B,A,self.entry(s).value(i,r))
                        else:eq=flip(pa(1,W.Z))
                        return done([X,Y,Z0],same_le(eq))
                    return decide(f,entry,entry)
                return decide(g,gate,gate)
            return read([(self.row(s),i,V(4240)),(self.row(s),suc(i),V(4241))],ready)
        cols=[self.cross(suc(i),j),self.cross(i,j),self.pair(i,j)]
        return linear(self.C,self.S,cols,terms,local)

    def add_score(self,i,li):
        """Sum the discrete derivative of the clipped quadratic."""
        def terms(y,x,d,g):
            return add(y,twice(mul(self.K,d))),add(add(x,d),twice(g))
        def local(s,lt,done):
            f=self.C.edge(s,i)
            def ready(A,B):
                a,b=A[0],B[0]
                def scores(T,U):
                    x,y=T[0],U[0]
                    before=self.reward(i).value(s,A,T)
                    after=self.reward(suc(i)).value(s,B,U)
                    def entry(p):
                        hit=self.entry(s).value(i,p)
                        d=self.column(i).value(s,p)
                        g=self.gated(i,i).value(s,p,A)
                        update=self.row(s).step(i,li,B,A,hit)
                        def adjust(e):
                            return y,U[1],rw(e,lambda r:self.pay.graph(r,y),U[2])
                        if p.f==f:cmp=self.pay.rise(a,T,adjust(update))
                        else:
                            same=self.pay.same(a,T,adjust(trans(update,pa(1,a))))
                            cmp=same_le(same)
                        return done([before,after,d,g],self.C.adj(cmp,*terms(x,y,d[0],g[0])))
                    return decide(f,entry,entry)
                def choose_now(T):
                    return self.pay.pick(b,V(4243),lambda U:scores(T,U))
                return self.pay.pick(a,V(4242),choose_now)
            return read([(self.row(s),i,V(4240)),(self.row(s),suc(i),V(4241))],ready)
        cols=[self.score(i),self.score(suc(i)),self.deg(i),self.cross(i,i)]
        return linear(self.C,self.S,cols,terms,local)


    def conditions(self):
        i,j,x=vs(4310,3)
        degree=Ball(j,self.M,schema([self.deg(j).given(self.S,x)],EQ(x,self.P)))
        pairs=Ball(j,self.M,Ball(i,j,schema([self.pair(i,j).given(self.S,x)],
                                           LE(mul(self.q,x),self.T))))
        return given([degree,pairs])

    def overlap(self,j,lj,pairs):
        """q G(i,j) <= T i for i<=j, by adding the ith pair count."""
        i,z=vs(4320,2)
        q,T,C=self.q,self.T,self.C
        def terms(u,x):return mul(q,x),mul(T,u)
        def first(xs):
            return C.adj(P.scale(q,take(self.empty(j),*xs)),*terms(W.Z,xs[0][0]))
        def advance(li,prev,old,now):
            def ready(A):
                pair_le=take(many(pairs,(j,lj),(i,li)),A)
                plus=take(self.add_cross(i,j,lt_trans(li,lj)),*now,*old,A)
                return C.derive(*terms(suc(i),now[0][0]),prev,pair_le,P.scale(q,plus))
            return read([(self.pair(i,j),self.S,z)],ready)
        return fold(j,i,4322,lambda u:[(self.cross(u,j),self.S)],terms,first,advance)

    def gain(self,degree,pairs):
        """Twice the ordered growth, retaining the spare diagonal T*i."""
        i,d,g=vs(4330,3)
        C,q,K,n,T=self.C,self.q,self.K,self.P,self.T
        def terms(u,x):
            return add(twice(prod(q,K,n,u)),mul(T,u)),add(add(mul(q,x),prod(q,n,u)),mul(T,sq(u)))
        def first(xs):
            x=xs[0][0]
            return C.adj(pa(5,mul(q,x)),*terms(W.Z,x))
        def advance(li,prev,old,now):
            def ready(A,B):
                de=take(inst(degree,i,li),A)
                cross=take(self.overlap(i,li,pairs),B)
                step=take(self.add_score(i,li),*old,*now,A,B)
                def payment(v):
                    return LE(add(old[0][0],twice(mul(K,v))),add(add(now[0][0],v),twice(g)))
                inc=rw(de,payment,step)
                return C.derive(*terms(suc(i),now[0][0]),prev,P.scale(q,inc),cross,cross)
            return read([(self.deg(i),self.S,d),(self.cross(i,i),self.S,g)],ready)
        return fold(self.M,i,4333,lambda u:[(self.score(u),self.S)],terms,first,advance)

    def conclude(self,Vpay,size,tan,Wgt,growth):
        C,q,K,n,M,u=self.C,self.q,self.K,self.P,self.M,self.U
        h,p=C.H,self.p
        lim=self.inputs[1]
        room=C.derive(mul(u,K),n,P.scale(prod(h,p,K,K),lim),
                      P.scale(prod(h,p,h,K),lim),P.scale(prod(h,p,h,h),lim))
        error=C.derive(mul(u,sq(M)),prod(n,q,q,K),
                       P.scale(mul(u,M),size),P.scale(mul(q,M),room),
                       P.scale(mul(n,q),size))
        lhs=mul(n,Vpay)
        rhs=add(Wgt,twice(prod(n,q,K)))
        final=C.derive(mul(q,lhs),mul(q,rhs),P.scale(n,tan),growth,
                       pa(5,mul(self.T,M)),error,P.scale(mul(q,n),size))
        return cancel_times(self.positive,final)

    def transfer(self):
        v,w=vs(4350,2)
        q,K,M=self.q,self.K,self.M
        degree,pairs=self.conditions()
        size,tan=given([LE(M,mul(q,K)),LE(add(mul(q,v),sq(M)),twice(prod(q,K,M)))])
        final=self.score(M).given(self.S,w)
        increase=take(self.gain(degree,pairs),final)
        proof=self.conclude(v,size,tan,w,increase)
        return close([v],[degree,pairs,size,tan],claim([final],proof))


def prove(C):
    t=Board(C)
    return close([t.K,t.S,t.M],t.inputs,pack(*t.laws,t.transfer()))


if __name__=='__main__':export(prove,*sys.argv[1:])
