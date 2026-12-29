"""Audit the local proof in which differences are factored at their roots."""
from audit_roots import Factors
from audit_conflict import Audit as Conflict
from audit_recover import Audit as Columns
from audit_slices import Slices
import sys


class Pointwise(Factors):
    def geometry(self):return [self.cols,self.intended,self.fit_base]

    def constraints(self):
        col,truth,_=super().constraints()
        k,j,a,y,u,w=self.variables(6484,6)
        U=self.codes
        f,=self.variables(6760,1)
        pair=[self.fit(j,a,y,u),self.fit(j,w,y,u)]
        zeros=self.every(y,self.p,self.every(u,U,self.close([],pair,self.vanishes(f,y))))
        covered=self.some(f,U,self.both(self.at_degree(f,self.r),zeros))
        on=self.every(w,U,self.imp(-self.eq(a,w),covered))
        return [col,truth,self.every(j,self.cols,self.every(a,U,on))]

    def witnesses(self,o):
        p,U=self.p,self.codes
        v,w,f,x,t,u=self.variables(6726,6)
        deg=self.at_degree(f,self.d)
        cover=self.every(x,p,self.imp(self.root(o,v,x),self.vanishes(f,x)))
        reps=self.every(v,U,self.some(f,U,self.both(deg,cover)))
        base=self.add(o,self.n,self.p,self.mul(U,p),self.mul(self.add(self.mul(v,U),w),self.n))
        prior,slot=self.variables(4600,2)
        def charge(a):
            first,second=self.cell(o,a,v),self.cell(o,a,w)
            agree=self.both(self.imp(first,second),self.imp(second,first))
            tag=lambda b:self.rel(self.add(base,b),slot)
            fresh=self.some(slot,self.P,self.both(tag(a),-self.some(prior,a,tag(prior))))
            return self.imp(agree,fresh)
        one=self.every(t,self.P,charge(t))
        pos=self.add(self.P,self.add(self.mul(x,p),u))
        two=self.every(x,p,self.imp(-self.vanishes(f,x),self.every(u,p,charge(pos))))
        s,=self.variables(6225,1)
        active=lambda a:self.some(s,p,self.root(o,a,s))
        both=self.some(f,U,self.conj(deg,one,two))
        rule=self.close([],[active(v),active(w),-self.eq(v,w)],both)
        return [reps,self.every(v,U,self.every(w,U,rule))]

    def ledger(self,l,r,start,o):
        _,_,point=self.unpair(super().ledger(l,r,start,o),3)
        return self.conj(*self.witnesses(o),point)


class Isolation(Pointwise,Slices):
    def __init__(self):
        super().__init__()
        self.codes,=self.variables(6409,1)
        self.o,self.d,self.err=self.variables(6100,3)

    def inputs(self):return [*super().inputs()[:3],*self.division()]

    def parameters(self):return [self.codes,self.o,self.d,self.err,self.r,self.degree,self.zeros]

    def claim(self,part):
        first,proof=self.pair(part)
        v,=self.variables(6200,1)
        score=self.counter('prediction score',first,[v],self.n,self.one,
                           lambda t,u:self.bit(self.cell(self.o,t,v),u))
        x,a,_,s=self.variables(6201,4)
        good=self.some(x,self.B,self.both(score(self.n,x,a),self.le(self.add(self.P,self.err),x)))
        goal=self.some(s,self.p,self.every(a,self.codes,-self.both(good,self.root(self.o,a,s))))
        assert proof==self.close([],self.witnesses(self.o),goal) and self.bounded[abs(proof)]
        print('Isolation with root sets and ordinary multiplier labels confirmed')


class Ranks(Pointwise,Columns):
    def parameters(self):return [*super().parameters(),self.d,self.degree,self.zeros]

    def claim(self,part):
        score,count,rest=self.counters(part)
        inputs=[*self.division(),*self.constraints(),self.collected(score,count)]
        assert rest==self.close([],inputs,self.restore(score)) and self.bounded[abs(rest)]
        print('Factoring roots at distinct ranks and column recovery confirmed')


class Audit(Pointwise,Conflict):
    def parameters(self):return [*super().parameters(),self.degree,self.zeros]
    def needs(self,row):return [*self.division(),*super().needs(row)]


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    mode=sys.argv[2] if len(sys.argv)>2 else 'division'
    {'division':Audit,'rank_roots':Ranks,'factor_isolation':Isolation}[mode]().check(sys.argv[1])
