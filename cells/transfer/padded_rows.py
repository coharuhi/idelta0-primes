"""Block padding for doubling. A row can have any number of outputs."""
from short import *
from triple import split_digit


class Arithmetic:
    def __init__(self):
        self.norm,self.adj,self.derive=setup_normal()


class Padding:
    def __init__(self,C,n,M,N,offset=None):
        self.C,self.n,self.M,self.N,self.offset=C,n,M,N,offset
        i,j,h=vs(7630,3)
        m=self.m=twice(n)
        self.pos=hyp(LT(W.Z,n))
        self.room=hyp(LE(add(M,m),twice(N)))
        self.total=hyp(Ball(i,m,Bex(h,n,self.edge(i,h))))
        same=chain(self.edge(i,h),self.edge(j,h),EQ(i,j))
        self.disjoint=hyp(every([(i,m),(j,m),(h,n)],same))

    def inputs(self):return [self.pos,self.room,self.total,self.disjoint]

    def edge(self,i,h):
        return R(i if self.offset is None else add(self.offset,i),h)

    def reaches(self,x,y):
        b,i,h=vs(7633,3)
        row=EQ(x,add(mul(self.m,b),i))
        col=EQ(y,add(mul(self.n,b),h))
        return some([(b,suc(x)),(i,self.m),(h,self.n)],conj(row,col,self.edge(i,h)))

    def fill(self):
        C,m,n,M,N=self.C,self.m,self.n,self.M,self.N
        x,b,i,h,y=vs(7636,5)
        lx=hyp(LT(x,M))
        target=Bex(y,N,self.reaches(x,y))
        def block(lb,li,row):
            low=right(flip(row),D.in_sum(mul(m,b),i))
            fits=le_le(D.add_r(le_le(low,weak_lt(lx)),m),self.room)
            # n*b+h < n*b+n and twice the latter is at most twice N.
            bound=add(mul(n,b),n)
            two=twice(W.O)
            cap=cancel_times(at(D.zgt,W.O),C.adj(fits,mul(two,bound),mul(two,N)))
            def cell(lh,edge):
                out=add(mul(n,b),h)
                hit=put(self.reaches(x,out),[(b,lb),(i,li),(h,lh)],pack(row,refl(out),edge))
                return give(target,out,lt_le(D.add_l(mul(n,b),lh),cap),hit)
            return get(inst(self.total,i,li),h,cell)
        div=at(use(at(D.div,m),twice_pos(self.pos)),x)
        return intro_all([(x,M)],wrap_ex(div,[b,i],block))

    def separate(self):
        n,m=self.n,self.m
        x,z,y=vs(7641,3)
        b,i,h,c,j,k=vs(7644,6)
        f,g=self.reaches(x,y),self.reaches(z,y)
        def first(_,li,lh,data):
            leftrow,leftcol,a=split(data,3)
            def second(_,lj,lk,more):
                rightrow,rightcol,d=split(more,3)
                same=trans(flip(leftcol),rightcol)
                block,hole=split_digit(self.pos,b,c,h,k,lh,lk,same)
                other=rw(flip(hole),lambda u:self.edge(j,u),d)
                index=apply(many(self.disjoint,(i,li),(j,lj),(h,lh)),a,other)
                return combine(leftrow,lift(block,lambda t:add(mul(m,t),i)),
                               lift(index,lambda r:add(mul(m,c),r)),flip(rightrow))
            return wrap_ex(hyp(g),[c,j,k],second)
        result=wrap_ex(hyp(f),[b,i,h],first)
        return gens([x,z,y],intros([f,g],result))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    n,M,N=vs(7627,3)
    p=Padding(Arithmetic(),n,M,N)
    finish(close([n,M,N],p.inputs(),pair(p.fill(),p.separate())))


if __name__=='__main__':prove(*sys.argv[1:])
