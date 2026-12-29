"""Pack identifying triples in a bounded integer, by rank among the hits.
Each actual candidate has a positive index. Row zero is a reference copy.
"""
from route import *
from bias import Paired,compare_rows


def tape_of(C):
    source=reuse.copy(C.kit.resolve()/'tape')
    t=Tape([C.h,C.B,C.X,C.m],source)
    for key in ('seed','update','total','unique','width','one'):
        f=getattr(t,key)
        for src in C.frame[:4]:f=cut(src,f)
        setattr(t,key,f)
    return t


def fit_height(C,room):
    # L^2 <= H, H^12 <= h^16. If h<L, then h^16<H^8.
    L=W.expr[D.data(room)[1]][1]
    short=hyp(LT(C.h,L))
    h2=lt_trans(D.mul_lt(short,C.pos),D.mul_l(lt_trans(C.pos,short),short))
    lt=lt_le(h2,room)
    pos=C.pos
    for _ in range(3):
        pos=product(pos,pos)
        lt=lt_trans(D.mul_lt(lt,pos),D.mul_l(lt_trans(pos,lt),lt))
    bound=le_le(D.factor(C.high[2],squares(C.H,3)),C.span)
    return prove_by_contra(short.f,lt,bound)


def join_pos(p,px,py,n):
    # x<n and y<p give p*x+y < p*n.
    x,_=D.data(px)
    y,b=D.data(py)
    return lt_le(D.under(b,add(mul(b,x),y),p,x,y,py,refl(add(mul(b,x),y)))[1],
                 D.times_l(p,D.discard(x,n,px)))


class Catalog:
    def init_catalog(self):
        C=self.C
        self.tape=tape_of(C)
        self.length=suc(self.r)
        self.space=hyp(LE(sq(self.length),C.H))
        self.rooms=fit_height(C,self.space)
        self.valbase=V(6400)
        C.height(mul_le(D.factor(C.high[2],self.p),pa(15,self.P)),4)
        self.triple_cap=C.small(C.below())

    def has_rank(self,k,i):
        y=V(6401)
        return Bex(y,self.p,conj(LT(i,self.C.B),self.howmany(k).graph(y,i),
                                 self.certified(self.long_offset(k,y))))

    def ranks(self,k,high):
        # If no hit starts at i, induction never lets the prefix pass i.
        i,u,z=vs(6402,3)
        count=self.howmany(k)
        wanted=self.has_rank(k,i)
        without=hyp(-wanted)
        def first(xs):
            X,=xs
            return left(flip(count.zero(X)),pa(5,i))
        def step(lt,prev,old,now):
            X,=old
            Y,=now
            a,la,g=X
            ind=self.certificate_bit(k)
            def forward(hit):
                delta=ind.value(u,hit)
                eq=count.step(u,lt,Y,X,delta)
                def tight(e):
                    li=rw(e,lambda v:LT(v,self.C.B),la)
                    arg=rw(e,lambda v:count.graph(u,v),g)
                    found=give(wanted,u,lt,pack(li,arg,hit))
                    return absurd(found,without,LE(suc(a),i))
                inc=with_le(prev,lambda less:D.discard(a,i,less),tight)
                return left(flip(eq),inc)
            def stay(miss):
                eq=count.step(u,lt,Y,X,ind.value(u,miss))
                return left(flip(trans(eq,pa(1,a))),prev)
            return decide(ind.pred(u),forward,stay)
        small=fold(self.p,u,6405,lambda t:[(count,t)],lambda t,x:(x,i),first,step)
        def finish(lz,data):
            g,big=split(data)
            upper=take(small,(z,lz,g))
            ir=D.from_succ(i,self.r,hyp(LT(i,self.length)))
            return prove_by_contra(without.f,big,le_le(upper,ir))
        result=intro_all([(i,self.length)],get(high,z,finish))
        stats('each requested rank exists')
        return result

    def join(self,x,y):return add(mul(self.p,x),y)
    def triple(self,y,s,z):return self.join(self.join(y,s),z)

    def triple_small(self,ly,ls,lz):
        pos=self.C.high[2]
        return lt_trans(join_pos(pos,join_pos(pos,ly,ls,self.p),lz,self.P),self.triple_cap)


class Local(Advice,Paired,Isolate):
    """Just the two counters needed for a standalone packing proof."""
    def __init__(self,C):
        self.C=C
        self.T0,self.err,self.mark,self.long_mark=vs(6000,4)
        self.start0,self.stride,self.r=vs(6300,3)
        self.o,self.d,self.bias=vs(6100,3)
        self.p=sq(sq(C.H))
        self.P=sq(self.p)
        self.n=twice(self.P)
        self.threshold=add(self.P,self.bias)
        self.two=hyp(LE(twice(W.O),self.p))
        self.ln=C.adj(P.scale(self.P,self.two),self.n,C.below())
        self.laws=[]
        v=V(6200)
        self.raw=self.build('competitor scores',[v],self.ln,self.raw_col(v),2)
        self.raw_family=gen(self.o,self.laws[-1])
        self.read_score=C.family(self.raw_family)
        self.keys=W.sub(self.isolated(),self.bias,self.err)
        self.isolation=self
        k=V(6303)
        self.howmany=self.build('certified slices',[k],
                                le_le(D.factor(C.high[2],self.p),D.factor(C.high[2],self.P)),
                                self.certificate_bit(k),1)
        self.certified_laws=self.laws[-1]
