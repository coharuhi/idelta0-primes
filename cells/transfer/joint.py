"""Two requests for one graph, for both agreement and row products."""
from minimum import Minimum
from agreement import ProductRows,matching
from factor_isolation import Geometric
from slices import *


class Two:
    """Require G at (a,b) and (c,d). No condition at other points."""
    def __init__(self,a,b,c,d,graph):
        self.x,self.y=vs(7610,2)
        self.args=[(self.x,suc(add(a,c))),(self.y,suc(add(b,d)))]
        self.points=[(a,b),(c,d)]
        self.graph=graph

    def choice(self,x,y):
        return OR(*(AND(EQ(a,x),EQ(b,y)) for a,b in self.points))

    def formula(self):
        x,y=self.x,self.y
        return every(self.args,IF(self.choice(x,y),self.graph(x,y)))

    def join(self,left0,right0):
        x,y=self.x,self.y
        test=self.choice(x,y)
        h,k=W.expr[test][1:]
        def case(proof,b,chosen):
            u,v=split(hyp(chosen))
            part=rw(u,lambda z:self.graph(z,b),proof)
            return rw(v,lambda z:self.graph(x,z),part)
        value=cases(hyp(test),case(left0,self.points[0][1],h),case(right0,self.points[1][1],k))
        return intro_all(self.args,intro(test,value))

    def read(self,requests,index):
        def bound(a,c):
            le=D.in_sum(a,c) if index==0 else right(pa(3,c,a),D.in_sum(c,a))
            return D.bounded_succ(le)
        x,y=self.points[index]
        terms=list(zip((x,y),[bound(a,c) for a,c in zip(*self.points)]))
        other=W.expr[self.choice(x,y)][2-index]
        match=ors(pair(refl(x),refl(y)),other,not index)
        return use(many(requests,*terms),match)


class JointProduct(ProductRows):
    def reads(self,t,x,y):
        return Two(self.p,x,self.i,y,self.row(t).graph)

    def graph(self,t,v):
        x,y=vs(6105,2)
        return some([(x,self.C.B),(y,self.C.B)],
                    AND(self.reads(t,x,y).formula(),EQ(v,mul(x,y))))

    def value(self,t,A,D0):
        x,b,g=A
        y,c,h=D0
        z=mul(x,y)
        both=self.reads(t,x,y).join(g,h)
        pr=put(self.graph(t,z),[(x,b),(y,c)],pair(both,refl(z)))
        return z,le_lt(self.small(t,A,D0),self.fit),pr

    def unpacked(self,t,A,offset,fn):
        x,y=vs(offset,2)
        def get0(lx,ly,body):
            both,e=split(body)
            reads=self.reads(t,x,y)
            return fn((x,lx,reads.read(both,0)),(y,ly,reads.read(both,1)),e)
        return wrap_ex(A[2],[x,y],get0)


class JointIsolation(Geometric):
    def product(self,i):return JointProduct(self.C,self.row,self.p,i)

    def arrows(self,t,i,j):
        f=lambda x:self.C.edge(t,x)
        return Two(i,j,j,i,lambda x,y:IF(f(x),f(y)))

    def equal(self,i,j):
        return Indicator(self.C,lambda t:self.arrows(t,i,j).formula())

    def directions(self,t,i,j,agree):
        arrows=self.arrows(t,i,j)
        return tuple(arrows.read(agree,k) for k in (0,1))

    def compare_bits(self,t,i,j,p,q):
        f,g=self.C.edge(t,i),self.C.edge(t,j)
        same=matching(f,g,p,q)
        arrows=self.arrows(t,i,j)
        if (p.f==f)==(q.f==g):return arrows.join(*split(same))
        agree=hyp(arrows.formula())
        return prove_by_contra(agree.f,pair(*self.directions(t,i,j,agree)),same)


class Joint(Minimum):
    isolation_class=JointIsolation


def prove(C):
    t=Joint(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))
