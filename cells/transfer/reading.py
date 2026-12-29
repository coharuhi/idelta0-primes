"""Exactly one reading in each block of q for each representative."""
from children import *


def move_index(col,eq,A):
    x,b,g=A
    return x,b,rw(eq,lambda u:col.graph(u,x),g)


class Readings(Children):
    def frequency(self):
        j,b,r,t=vs(4500,4)
        q=self.q
        def at0(d):return self.C.edge(add(mul(b,q),d),j)
        only=Ball(t,q,IF(at0(t),EQ(t,r)))
        return hyp(Ball(j,self.M,Ball(b,self.P,Bex(r,q,AND(at0(r),only)))))

    def degree(self,frequency):
        j,b,r=vs(4311,1)+vs(4510,2)
        q,n,C=self.q,self.P,self.C
        lj=hyp(LT(j,self.M))
        d=self.deg(j)
        def first(xs):
            return d.zero(move_index(d,mul0(q),xs[0]))

        def advance(lb,prev,before,after):
            start=mul(b,q)
            end=C.norm(mul(suc(b),q),add(start,q))
            bound=P.scale(q,D.discard(b,n,lb))
            top=C.adj(bound,add(start,q),self.S)
            def owner(lr,data):
                hit,only=split(data)
                def base(A,B):return d.same(start,move_index(d,pa(1,start),A),B)
                def increments(t,lt,old,now,eq,comp,done):
                    k=add(start,t)
                    yes=at_unique(t,r,lt,comp,hit,only,lambda x:self.C.edge(add(start,x),j))
                    inc=self.column(j).value(k,yes)
                    lk=lt_le(D.add_l(start,lt),top)
                    up=move_index(d,C.norm(add(start,suc(t)),suc(k)),now[0])
                    f=d.step(k,lk,up,old[0],inc)
                    g=d.same(start,old[1],now[1])
                    if comp.f==EQ(r,t):
                        result=combine(f,lift(eq,suc),lift(g,suc))
                    else:
                        h=lift(g,suc) if comp.f==LT(r,t) else g
                        result=combine(f,pa(1,old[0][0]),eq,h)
                    return done(result)
                step=single_change(q,r,lr,[d,d],base,increments,lambda u:[add(start,u),start])
                change=take(step,move_index(d,end,after[0]),before[0])
                return trans(change,lift(prev,suc))
            return get(many(frequency,(j,lj),(b,lb)),r,owner)

        count=induct(n,b,4512,lambda u:[(d,mul(u,q))],lambda u,x:EQ(x,u),first,advance)
        x=V(4312)
        reading=d.given(self.S,x)
        result=intro_all([(j,self.M)],claim([reading],take(count,reading)))
        return check(self.conditions()[0].f,result)


def prove(C):
    t=Readings(C)
    conditions=[*t.partition(),t.frequency(),t.conditions()[1]]
    own,cap,freq,pairs=conditions
    degree=t.degree(freq)
    stats('exact degree')
    claim0=close([],conditions,t.merge(own,cap,degree,pairs))
    return close([t.K,t.M],t.inputs,pack(*t.laws,claim0))


if __name__=='__main__':export(prove,*sys.argv[1:])
