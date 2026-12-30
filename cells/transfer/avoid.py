"""One point outside all the exceptional sets, using two prefix unions.
The only facts about polynomials are degree zero and division with
preservation of the other roots. Both counts of unions are derived.
"""
from applied import Applied
from roots import Roots
from short import *


class Totals:
    """As a function of a, read a count depending on a at its full length."""
    def __init__(self,family,length):
        self.family,self.length=family,length
        v=V(7744)
        self.total=gen(v,at(family(v).total,length))

    def given(self,a,x):return self.family(a).given(self.length,x)


class Unions:
    """Count the union of the first a sets of points. Each added set
    need only be included in a set with a known upper bound.
    """
    def __init__(self,C,p,col,member,index=7745):
        self.index=index
        self.C,self.p,self.col,self.member=C,p,col,member

    def occupied(self,a,s):
        i=V(self.index)
        return Bex(i,a,self.member(i,s))

    def bit(self,a):return Indicator(self.C,lambda s:self.occupied(a,s))

    def empty(self):
        def missing(s,ls,done):
            goal=self.occupied(W.Z,s)
            i=V(7746)
            bad=get(hyp(goal),i,lambda li,_:absurd(li,pa(5,i),LT(W.Z,W.Z)))
            no=prove_by_contra(goal,bad,pa(15,W.Z))
            return done([self.bit(W.Z).value(s,no)],pa(15,W.Z))
        return linear(self.C,self.p,[self.col(W.Z)],lambda x:(x,W.Z),missing)

    def increment(self,a,extra,indicator,cover):
        old,new=self.bit(a),self.bit(suc(a))
        i=V(7746)
        def local(s,ls,done):
            def compare(X,Y,Z):
                u,v,w=X[0],Y[0],Z[0]
                rhs=add(v,w)
                def yes(found):
                    def which(li,p):
                        def before(q):
                            then=give(old.pred(s),i,q,p)
                            one=use(proj(Y[2],0),then)
                            return left(one,D.in_sum(v,w))
                        def here(e):
                            change=rw(e,lambda k:self.member(k,s),p)
                            now=cover(s,ls,change)
                            one=use(proj(Z[2],0),now)
                            return left(one,right(pa(3,w,v),D.in_sum(w,v)))
                        return with_le(D.from_succ(i,a,li),before,here)
                    return left(flip(use(proj(X[2],0),found)),get(found,i,which))
                def no(absent):
                    return left(flip(use(proj(X[2],1),absent)),pa(5,rhs))
                return done([X,Y,Z],decide(new.pred(s),yes,no))
            return new.pick(s,lambda X:old.pick(s,lambda Y:indicator.pick(s,lambda Z:compare(X,Y,Z))))
        cols=[self.col(suc(a)),self.col(a),extra]
        return linear(self.C,self.p,cols,lambda x,y,z:(x,add(y,z)),local)

    def budget(self,n,price,at_index,base):
        a,b=vs(base,2)
        totals=Totals(self.col,self.p)
        def start(xs):
            return right(flip(mul0(price)),take(self.empty(),*xs))
        def step(la,prev,old,now):
            def pay(extra,indicator,bound,cover):
                gain=self.increment(a,extra,indicator,cover)
                def add_price(Z):
                    cmp=take(gain,now[0],old[0],Z)
                    enough=plus_bounds(prev,take(bound,Z))
                    return le_le(cmp,self.C.adj(enough,add(old[0][0],Z[0]),mul(suc(a),price)))
                return read([(extra,self.p,b)],add_price)
            return at_index(a,la,pay)
        return fold(n,a,base+2,lambda j:[(totals,j)],lambda j,x:(x,mul(j,price)),start,step)

    def miss(self,n,upper,room):
        s,x=vs(7756,2)
        goal=Bex(s,self.p,-self.occupied(n,s))
        def local(t,lt,done):
            neg=hyp(-self.occupied(n,t))
            blocked=give(goal,t,lt,neg)
            occurs=prove_by_contra(neg.f,blocked,hyp(-goal))
            return done([self.bit(n).value(t,occurs)],pa(15,W.O))
        full=affine(self.C,self.p,[self.col(n)],lambda t,y:(t,y),local)
        def finish0(X):
            too_many=le_le(take(full,X),take(upper,X))
            return prove_by_contra(-goal,room,too_many)
        return read([(self.col(n),self.p,x)],finish0)


class Avoid:
    """Bad events indexed by i < j < l and s < p. No choice of a
    sequence of exceptional polynomials is used at any point.
    """
    def __init__(self,C,F,l,base,level=0):
        self.level=level
        self.C,self.F,self.l,self.base=C,F,l,base
        self.p=F.p

    def bad(self,i,j,s):return R(add(self.base,add(mul(j,self.l),i)),s)

    def root_cover(self,i,j):
        F=self.F
        f,s=vs(7758,2)
        implication=Ball(s,self.p,IF(self.bad(i,j,s),F.zero(f,s)))
        return Bex(f,F.U,AND(F.at_degree(f,F.d),implication))

    def condition(self):
        i,j=vs(7760,2)
        return every([(j,self.l),(i,j)],self.root_cover(i,j))

    def choose(self,short,degree,covered):
        C,F,l=self.C,self.F,self.l
        a,j,f=vs(7762,3)
        p=self.p
        def row(v):
            return Unions(C,p,lambda b:first_rows(v,b),lambda i,s:self.bad(i,v,s))
        # The indicators only need the predicates, before the corresponding
        # prefix graphs have been constructed.
        first_rows=C.family(C.sum('bad points for one index',[j,a],F.lp,row(j).bit(a),self.level))
        all_rows=Unions(C,p,lambda b:second_rows(b),lambda v,s:row(v).occupied(v,s),7771)
        second_rows=C.family(C.sum('bad points for all indices',[a],F.lp,all_rows.bit(a),self.level))
        def total(v,lv,pay):
            one=row(v)
            def individual(i,li,done):
                witness=many(covered,(v,lv),(i,li))
                def select(lf,data):
                    deg,covers=split(data)
                    bound=F.limited(F.d,D.in_sum(F.d,F.r),f,lf,deg)
                    return done(F.count(f),F.bit(f),bound,lambda s,ls,h:use(inst(covers,s,ls),h))
                return get(witness,f,select)
            upper=one.budget(v,F.d,individual,7747)
            x=one.col(v).given(p,V(7765))
            less=le_le(take(upper,x),mul_le(weak_lt(lv),pa(15,F.d)))
            return pay(one.col(v),one.bit(v),claim([x],less),lambda s,ls,h:h)
        limited=all_rows.budget(l,mul(l,F.d),total,7751)
        # l^2 d <= H^3 < H^4. The counting frame has 0 < h < H.
        more=le_lt(one_le(C.pos),C.h_below_H)
        cube=mul(C.H,sq(C.H))
        big=D.mul_lt(more,product(C.hp,C.high[1]))
        gap=L(eq1(cube),H(C.norm(mul(C.H,cube),p),big))
        room=le_lt(mul_le(short,mul_le(short,degree)),gap)
        return all_rows.miss(l,limited,room)


def prove(C):
    C.codes,d,r,l,base=vs(7766,5)
    F=Roots(C,d,r)
    trial=Avoid(C,F,l,base)
    short,degree,covered=given([LE(l,C.H),LE(d,C.H),trial.condition()])
    answer=trial.choose(short,degree,covered)
    return close([C.codes,d,r,l,base,F.degree,F.zeros],
                 [short,degree,F.empty,F.factor,covered],answer)


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
