"""Decode the reader, its key, the sample position and the prediction side."""
from edit_address import Addresses,SimpleNamespace
from comparison_rows import either_of,introduce,eliminate
from triple import split_digit
from neighbours import iff
from short import *


class QueryCell(Addresses):
    def __init__(self,C,o,r,U,T,p,pr,pu,pp):
        super().__init__(C,o,r,U,T,pr,pu)
        self.p,self.pp,self.P=p,pp,sq(p)
        self.keys=[(k,post) for k in range(3) for post in (False,True)]

    def bounds(self,k):
        return (self.U,self.p,self.P) if k==2 else (self.T,self.U,self.P)

    def number(self,k,a,b):
        if k==2:return add(twice(mul(self.T,self.U)),add(mul(a,self.p),b))
        t=twice(add(mul(a,self.U),b))
        return suc(t) if k else t

    def offset(self,k,a,b):
        return add(self.o,mul(self.r,self.number(k,a,b)))

    def index(self,t,post):return add(self.P,t) if post else t

    def entries(self,o,index,fn):
        a,b,t=vs(3204,3)
        def entry(k,post):
            args=list(zip((a,b,t),self.bounds(k)))
            info=conj(EQ(o,self.offset(k,a,b)),EQ(index,self.index(t,post)),fn(k,a,b,t,post))
            return some(args,info)
        return [entry(k,post) for k,post in self.keys]

    def read(self,o,index,fn):return either_of(self.entries(o,index,fn))

    def insert(self,k,post,a,b,t,la,lb,lt,fn,value):
        o,index=self.offset(k,a,b),self.index(t,post)
        ways=self.entries(o,index,fn)
        n=self.keys.index((k,post))
        data=put(ways[n],[(a,la),(b,lb),(t,lt)],pack(refl(o),refl(index),value))
        return introduce(ways,n,data)

    def each(self,proof,fn):
        a,b,t=vs(3207,3)
        def way(n,hit):
            k,post=self.keys[n]
            def got(la,lb,lt,body):return fn(k,post,a,b,t,la,lb,lt,*split(body,3))
            return wrap_ex(hit,[a,b,t],got)
        return eliminate(proof,len(self.keys),way)

    def divide_key(self,m,a,b,c,d,lb,ld,eq,pos):
        def normal(a,b):return lift(pa(12,a,m),lambda q:add(q,b))
        both=combine(flip(normal(a,b)),eq,normal(c,d))
        return split_digit(pos,a,c,b,d,lb,ld,both)

    def same_cell(self,k,a,b,la,lb,j,c,d,lc,ld,eq,goal,fn):
        if (k==2)!=(j==2):
            def clash(i,x,y,lx,ly,u,v,same):
                where=self.region(x,y,bool(i),ly)
                below=L(same,self.below(x,lx,where))
                return absurd(below,self.long(u,self.p,v),goal)
            if k==2:return clash(j,c,d,lc,ld,a,b,flip(eq))
            return clash(k,a,b,la,lb,c,d,eq)
        first,last=self.number(k,a,b),self.number(j,c,d)
        e=cancel_left(eq,mul(self.r,first),mul(self.r,last))
        inner=D.anti(cancel_times(self.pr,same_le(e)),cancel_times(self.pr,same_le(flip(e))))
        if k==2:
            q=cancel_left(inner,add(mul(a,self.p),b),add(mul(c,self.p),d))
            return fn(*self.divide_key(self.p,a,b,c,d,lb,ld,q,self.pp))
        x,y=add(mul(a,self.U),b),add(mul(c,self.U),d)
        two=twice(W.O)
        def flag(i):return W.O if i else W.Z
        def adjust(i,t,z):return self.C.norm(add(mul(two,t),flag(i)),z)
        before=combine(adjust(k,x,first),inner,flip(adjust(j,y,last)))
        def small(i):return at(D.gt,W.O) if i else at(D.zgt,W.O)
        same,bit=split_digit(at(D.zgt,W.O),x,y,flag(k),flag(j),small(k),small(j),before)
        if k!=j:
            wrong=bit if k else flip(bit)
            return absurd(H(wrong,pa(6)),pa(15,W.Z),goal)
        return fn(*self.divide_key(self.U,a,b,c,d,lb,ld,same,self.pu))

    def decode(self,k,post,a,b,t,la,lb,lt,fn):
        o,index=self.offset(k,a,b),self.index(t,post)
        request=self.read(o,index,fn)
        good=fn(k,a,b,t,post)
        def obtained(j,second,c,d,s,lc,ld,ls,eq,where,value):
            if second!=post:
                if post:return absurd(L(flip(where),ls),D.in_sum(self.P,t),good)
                return absurd(L(where,lt),D.in_sum(self.P,s),good)
            pos=cancel_left(where,t,s) if post else where
            def same(first,last):
                one=rw(flip(first),lambda z:fn(k,z,d,s,post),value)
                two=rw(flip(last),lambda z:fn(k,a,z,s,post),one)
                return rw(flip(pos),lambda z:fn(k,a,b,z,post),two)
            return self.same_cell(k,a,b,la,lb,j,c,d,lc,ld,eq,good,same)
        out=self.each(hyp(request),obtained)
        back=self.insert(k,post,a,b,t,la,lb,lt,fn,hyp(good))
        return check(iff(request,good),pair(intro(request,out),intro(good,back)))

    def theorem(self,fn):
        a,b,t=vs(3210,3)
        def side(k):
            args=list(zip((a,b,t),self.bounds(k)))
            hs=given([LT(x,n) for x,n in args])
            cases0=[self.decode(k,post,a,b,t,*hs,fn) for post in (False,True)]
            return intro_all(args,pair(*cases0))
        return pack(*map(side,range(3)))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    C=SimpleNamespace(norm=setup_normal()[0])
    args=vs(3213,5)
    o,r,U,T,p=args
    gs=given([LT(W.Z,r),LT(W.Z,U),LT(W.Z,p)])
    q=QueryCell(C,*args,*gs)
    def test(k,a,b,t,post):
        h=[W.Z,W.O,twice(W.O)][k]
        return R(add(h,mul(a,b)),suc(t) if post else t)
    finish(close(args,gs,q.theorem(test)))


if __name__=='__main__':prove(*sys.argv[1:])
