"""Ordinary multiplier labels are required only away from the zero set.
The numerical allowance for them is qN <= P.
"""
from audit_division import Audit as Previous
from audit_packing import Statement
from audit_roots import Factors
import sys


class Ordinary:
    def inputs(self):
        facts=super().inputs()
        i=facts.index(self.le(self.mul(self.q,self.N),self.T))
        facts[i:i+1]=[self.le(self.mul(self.q,self.N),self.P),self.le(self.d,self.H)]
        return facts

    def requirements(self):
        own,frequency,slots,_=super().requirements()
        add,mul=self.add,self.mul
        i,j,f,x,u,t=self.variables(6780,6)
        b=add(mul(x,self.p),u)
        row=add(mul(b,self.q),t)
        base=self.shift(add(self.S,self.q,mul(self.q,self.M)))
        off=add(base,mul(add(mul(i,self.M),j),self.S))
        prior,label=self.variables(4600,2)
        def marked(v):return self.rel(add(off,v),label)
        ok=self.both(marked(row),-self.some(prior,row,marked(prior)))
        agree=self.both(self.edge(row,i),self.edge(row,j))
        rule=self.imp(agree,self.some(label,self.N,ok))
        point=self.every(x,self.p,self.imp(-self.vanishes(f,x),self.every(u,self.p,self.every(t,self.q,rule))))
        cover=self.some(f,self.codes,self.both(self.at_degree(f,self.d),point))
        return [own,frequency,slots,self.every(j,self.M,self.every(i,j,cover))]


class Merge(Ordinary,Factors,Statement):
    def __init__(self):
        super().__init__()
        self.codes,=self.variables(6409,1)
        self.d,=self.variables(6101,1)
        self.r,=self.variables(6302,1)

    def inputs(self):return [*super().inputs(),*self.division()]

    def parameters(self):return [self.K,self.M,self.N,self.codes,self.d,self.r,self.degree,self.zeros]


class Audit(Ordinary,Previous):pass


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    mode=sys.argv[2] if len(sys.argv)>2 else 'geometry'
    {'factor_merge':Merge,'geometry':Audit}[mode]().check(sys.argv[1])
