"""Audit the Section 7 correctness matrix without the generator."""
from audit_packing import Statement
import sys


class Columns(Statement):
    def __init__(self):
        super().__init__()
        self.o,self.d,self.bias,self.c=self.variables(6100,4)
        self.n=self.double(self.P)
        self.cut=self.add(self.P,self.mul(self.p,self.d))

    def parameters(self):return [self.o,self.d,self.bias]

    def inputs(self):
        return [self.le(self.double(self.one),self.p),self.le(self.d,self.p),
                self.lt(self.double(self.mul(self.p,self.P,self.d)),self.sq(self.bias))]

    def cell(self,a,i):return self.rel(self.add(self.o,a),i)

    def labels(self,offset,n,length,pred):
        r,u,s=self.variables(4600,3)
        tag=lambda x:self.rel(self.add(offset,x),u)
        fresh=self.both(tag(s),-self.some(r,s,tag(r)))
        return self.every(s,length,self.imp(pred(s),self.some(u,n,fresh)))

    def conditions(self):
        i,j=self.variables(6115,2)
        p,n=self.p,self.n
        add,mul=self.add,self.mul
        dup=lambda v:self.cell(add(n,j),v)
        space=lambda v:add(self.o,add(n,p),mul(v,p))
        reps=self.labels(space(j),self.d,p,dup)
        def same(v):
            x,y=self.cell(v,i),self.cell(v,j)
            return self.both(self.imp(x,y),self.imp(y,x))
        pair_space=add(space(p),mul(add(mul(j,p),i),n))
        upper=self.labels(pair_space,self.cut,n,same)
        return [self.every(j,p,reps),self.every(j,p,self.every(i,p,self.imp(-dup(i),upper)))]

    def score(self,b):
        return self.counter('prediction score',b,[self.c],self.n,self.one,
                            lambda x,v:self.bit(self.cell(x,self.c),v))

    def low(self,score):
        i,x=self.variables(6117,2)
        few=self.lt(x,self.add(self.P,self.bias))
        return self.some(i,self.p,self.some(x,self.B,self.both(score(self.n,x,i),few)))

    def claim(self,part):
        b,proof=self.pair(part)
        assert proof==self.close([],self.conditions(),self.low(self.score(b)))
        assert self.bounded[abs(proof)]
        print('Repetition and agreement label sets, exact bias threshold, and poor column confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Columns().check(sys.argv[1])
