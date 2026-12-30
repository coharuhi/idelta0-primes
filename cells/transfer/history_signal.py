"""Read a predicted bit from the least positive representative of a saved row."""
from canonical_edit import canonical,agree
from history import History,Book,Radix,iff,together,reverse
from long_tests import within
from short import *


class Signals(History):
    def __init__(self,b,bits,T,h,width,d,U,signal):
        super().__init__(b,bits,T,mul(width,suc(h)),d,U)
        self.h,self.width,self.signal=h,width,signal
        self.pw=hyp(LT(W.Z,width))

    def least(self,u):return canonical(self.bits,self.U,self.h,self.width,u)

    def beta(self,z,i,x):
        u=V(3825)
        body=conj(self.matches(z,i,u),self.least(u),self.signal(u,x))
        return Bex(u,self.U,body)

    def move(self,z,w,i,x,same):
        v=V(3826)
        goal=self.beta(w,i,x)
        def got(lv,data):
            old,least,pred=split(data,3)
            now=self.carry(z,w,i,v,same,old)
            return give(goal,v,lv,pack(now,least,pred))
        return get(hyp(self.beta(z,i,x)),v,got)

    def agreement(self,u,v,stored,other):
        t,j=vs(3015,2)
        lt,lj=given([LT(t,suc(self.h)),LT(j,self.width)])
        a=add(mul(self.width,t),j)
        la=within(self.pw,lt,lj)
        bit=together(reverse(inst(stored,a,la)),inst(other,a,la))
        out=intro_all([(t,suc(self.h)),(j,self.width)],bit)
        return check(agree(self.bits,self.U,self.h,self.width,u,v),out)

    def same(self,u,v,stored,other,least,best):
        def blocked(a,b,la,first,second,x,y):
            same=self.agreement(b,a,second,first)
            reject=proj(y,1)
            bad=give(-reject.f,a,la,pair(proj(x,0),same))
            return absurd(bad,reject,EQ(u,v))
        return tri(u,v,lambda lt:blocked(u,v,lt,stored,other,least,best),lambda e:e,
                   lambda lt:blocked(v,u,lt,other,stored,best,least))

    def fixed(self,z,i,u,x,lu,stored,least):
        v=V(3826)
        beta=self.beta(z,i,x)
        pred=self.signal(u,x)
        yes=give(beta,u,lu,pack(stored,least,hyp(pred)))
        def got(lv,data):
            other,best,hit=split(data,3)
            eq=self.same(v,u,other,stored,best,least)
            return rw(eq,lambda w:self.signal(w,x),hit)
        back=get(hyp(beta),v,got)
        return pair(intro(beta,back),intro(pred,yes))

    def theorem(self):
        z,w,i,u,x=vs(3827,5)
        stored,least,lu=given([self.matches(z,i,u),self.least(u),LT(u,self.U)])
        test=self.fixed(z,i,u,x,lu,stored,least)
        exact=close([z,i,u,x],[lu,stored,least],test)
        same=hyp(self.row(z,w,i))
        move=intro(self.beta(z,i,x),self.move(z,w,i,x,same))
        return pair(exact,close([z,w,i,x],[same],move))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    h,v,U=args=vs(3832,3)
    s=Signals(b,Radix(b,0),W.O,h,v,W.O,U,R)
    finish(close(args,[s.pw],s.theorem()))


if __name__=='__main__':prove(*sys.argv[1:])
