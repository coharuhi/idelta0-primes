"""One bounded history for a total choice relation depending on earlier rows."""
from field_blocks import Blocks,Radix
from neighbours import iff,together,reverse
from book import Book
from short import *


class History:
    def __init__(self,b,bits,T,v,d,U):
        self.b,self.bits=b,bits
        self.T,self.v,self.d,self.U=T,v,d,U
        self.pos,self.top,self.room=given([LT(W.Z,v),b.place(d,U),LT(mul(v,T),d)])
        self.pu=parts(self.top,[0,0])

    def cell(self,z,j,t):
        return self.bits.bit(self.U,z,add(mul(self.v,j),t))

    def bit(self,u,t):return self.bits.bit(self.U,u,t)

    def matches(self,z,j,u):
        t=V(3800)
        return Ball(t,self.v,iff(self.cell(z,j,t),self.bit(u,t)))

    def row(self,z,w,j):
        t=V(3800)
        return Ball(t,self.v,iff(self.cell(z,j,t),self.cell(w,j,t)))

    def prefix(self,z,w,n):
        j=V(3801)
        return Ball(j,n,self.row(z,w,j))

    def carry(self,z,w,j,u,equal,old):
        t=V(3800)
        lt=hyp(LT(t,self.v))
        now=together(reverse(inst(equal,t,lt)),inst(old,t,lt))
        return check(self.matches(w,j,u),intro_all([(t,self.v)],now))

    def append(self):
        z,n,u=vs(3802,3)
        w,j,t=V(3805),V(3801),V(3800)
        ln=hyp(LT(n,self.T))
        def entry(a,i):
            before=AND(LT(a,n),self.cell(z,a,i))
            here=AND(EQ(a,n),self.bit(u,i))
            return OR(before,here)
        bulk=Blocks(self.b,self.bits,self.T,self.v,self.d,self.U,entry)
        goal=Bex(w,self.U,AND(self.prefix(z,w,n),self.matches(w,n,u)))
        def got(lw,data):
            all_rows=proj(data,1)
            lj,lt=given([LT(j,n),LT(t,self.v)])
            def one(i,li,new):
                pair_at=many(all_rows,(i,li),(t,lt))
                switch=entry(i,t)
                _,first,last=W.expr[switch]
                bit=self.bit(u,t) if new else self.cell(z,i,t)
                if new:
                    impossible=absurd(proj(hyp(first),0),pa(15,n),bit)
                    yes=cases(hyp(switch),impossible,proj(hyp(last),1))
                    no=ors(pair(refl(n),hyp(bit)),first,False)
                else:
                    same=proj(hyp(last),0)
                    impossible=absurd(rw(same,lambda a:LT(a,n),lj),pa(15,n),bit)
                    yes=cases(hyp(switch),proj(hyp(first),1),impossible)
                    no=ors(pair(lj,hyp(bit)),last)
                return together(pair_at,pair(intro(switch,yes),intro(bit,no)))
            old=reverse(one(j,lt_trans(lj,ln),False))
            prior=intro_all([(j,n),(t,self.v)],old)
            last=intro_all([(t,self.v)],one(n,ln,True))
            return give(goal,w,lw,pair(prior,last))
        proof=get(bulk.build(),w,got)
        return gen(z,intro_all([(n,self.T)],gen(u,proof)))

    def assumptions(self,select):
        i,z,w,u=vs(3808,4)
        src=select(z,i,u)
        total=every([(i,self.T),(z,self.U)],Bex(u,self.U,src))
        keep=Ball(u,self.U,IF(src,select(w,i,u)))
        stable=every([(i,self.T),(z,self.U),(w,self.U)],IF(self.prefix(z,w,i),keep))
        return given([total,stable])

    def valid(self,select,z,n):
        i,u=vs(3812,2)
        entry=AND(select(z,i,u),self.matches(z,i,u))
        return Ball(i,n,Bex(u,self.U,entry))

    def run(self,select,total,stable):
        next_row=self.append()
        z,w,n,u,a=vs(3814,5)
        i,j=V(3812),V(3801)
        def done(k):return Bex(z,self.U,self.valid(select,z,k))
        def invariant(k):return IF(LE(k,self.T),done(k))
        empty=inst(hyp(self.valid(select,W.Z,W.Z)),i,hyp(LT(i,W.Z))).f
        zero=absurd(hyp(LT(i,W.Z)),pa(5,i),empty)
        base=intro(LE(W.Z,self.T),give(done(W.Z),W.Z,self.pu,intro_all([(i,W.Z)],zero)))
        bound=hyp(LE(suc(n),self.T))
        ln=lt_le(next_gt(n),bound)
        prior=use(hyp(invariant(n)),le_le(D.in_sum(n,W.O),bound))
        def old(lz,ok):
            pick=many(total,(n,ln),(z,lz))
            def place(lu,choice):
                def advance(lw,data):
                    equal,here=split(data)
                    li=hyp(LT(i,suc(n)))
                    def result(k):return Bex(
                        V(3813),self.U,AND(select(w,k,V(3813)),self.matches(w,k,V(3813))))
                    def enter(k,lk,prefix,x,lx,req,saved):
                        same=use(many(stable,(k,lk),(z,lz),(w,lw)),prefix)
                        good=use(inst(same,x,lx),req)
                        return give(result(k),x,lx,pair(good,saved))
                    earlier=hyp(LT(i,n))
                    lj=hyp(LT(j,i))
                    shrink=intro_all([(j,i)],inst(equal,j,lt_trans(lj,earlier)))
                    def keep(la,item):
                        chosen,record=split(item)
                        stored=self.carry(z,w,i,a,inst(equal,i,earlier),record)
                        return enter(i,lt_trans(earlier,ln),shrink,a,la,chosen,stored)
                    before=get(inst(ok,i,earlier),a,keep)
                    last=enter(n,ln,equal,u,lu,choice,here)
                    now=rw(flip(hyp(EQ(i,n))),result,last)
                    all0=cases(use(at(D.last,i,n),li),before,now)
                    return give(done(suc(n)),w,lw,intro_all([(i,suc(n))],all0))
                return get(at(inst(at(next_row,z),n,ln),u),w,advance)
            return get(pick,u,place)
        step=intro(bound.f,get(prior,z,old))
        success=induction(n,invariant(n),base,step)
        return use(at(success,self.T),pa(15,self.T))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    T,v,d,U=args=vs(3821,4)
    h=History(b,Radix(b,0),*args)
    def select(z,i,u):return R(add(mul(z,T),i),u)
    facts=h.assumptions(select)
    finish(close(args,[h.pos,h.top,h.room,*facts],h.run(select,*facts)))


if __name__=='__main__':prove(*sys.argv[1:])
