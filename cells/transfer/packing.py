"""A local moving-digit estimate from bounded, pointwise assumptions."""
from reading import *
from labels import Labels,new_labels


class Packing(Readings):
    def __init__(self,C):
        super().__init__(C)
        self.N=V(4006)
        self.ln=hyp(LE(self.N,C.below()))
        self.price=hyp(LE(mul(self.q,self.N),self.T))
        self.inputs.extend([self.ln,self.price])
        self.labels=Labels(C,self.build)

    def child_space(self,t):
        return self.C.shift(add(add(self.S,self.q),mul(t,self.M)))

    def pair_space(self,i,j):
        return add(self.child_space(self.q),mul(add(mul(i,self.M),j),self.S))

    def requirements(self):
        i,j,t=vs(4630,3)
        cap=Ball(t,self.q,new_labels(self.child_space(t),self.K,self.M,lambda x:self.assigned(t,x)))
        sep=Ball(j,self.M,Ball(i,j,new_labels(self.pair_space(i,j),self.N,self.S,
                                              lambda x:AND(self.C.edge(x,i),self.C.edge(x,j)))))
        return self.partition()[0],self.frequency(),hyp(cap),hyp(sep)

    def small_children(self,slots):
        t,x=vs(4412,2)
        lt=hyp(LT(t,self.q))
        lk=le_le(D.factor(self.inputs[0],self.K),self.lq)
        cap=self.labels.bound(self.child_space(t),self.K,lk,self.M,self.child(t),
                              self.entry(add(self.S,t)),inst(slots,t,lt))
        a=self.child(t).given(self.M,x)
        pr=intro_all([(t,self.q)],claim([a],take(cap,a)))
        return check(self.partition()[1].f,pr)

    def agreement(self,sep):
        i,j,x=vs(4310,3)
        li,lj=given([LT(i,j),LT(j,self.M)])
        count=self.labels.bound(self.pair_space(i,j),self.N,self.ln,self.S,self.pair(i,j),
                                self.agree(i,j),many(sep,(j,lj),(i,li)))
        a=self.pair(i,j).given(self.S,x)
        bound=le_le(P.scale(self.q,take(count,a)),self.price)
        pr=intro_all([(j,self.M),(i,j)],claim([a],bound))
        return check(self.conditions()[1].f,pr)

    def theorem(self):
        own,frequency,slots,labels=self.requirements()
        degree=self.degree(frequency)
        stats('exact degree')
        cap=self.small_children(slots)
        stats('child slots')
        pairs=self.agreement(labels)
        stats('pair labels')
        result=self.merge(own,cap,degree,pairs)
        return close([],[own,frequency,slots,labels],result)


def prove(C):
    t=Packing(C)
    # Only the three public counters occur in the statement.
    return close([t.K,t.M,t.N],t.inputs,pack(t.laws[0],t.laws[4],t.laws[6],t.theorem()))


if __name__=='__main__':export(prove,*sys.argv[1:])
