"""Audit both bit projections and the numerical choice of column count."""
from functools import lru_cache
from audit_comparison_merge import Audit as Previous
import sys


class Audit(Previous):
    remaining=15

    def __init__(self):
        super().__init__()
        self.choices[self.cols]=self.H

    def numerical(self):
        facts=[self.sizing.place(t.b,t.N) for t in (self.big,self.little)]
        facts.append(self.lt(self.zero,self.cols))
        return [*super().numerical(),*(self.change(f,self.choices) for f in facts)]

    def retained(self,inputs):
        long,edit,short,public,banks,scores=super().retained(inputs)
        assert long==self.big.separated() and short==self.little.separated()
        return [edit,public,banks,scores]

    def verify(self,path):
        super().verify(path)
        # Count on the actual statement, independently of the list of
        # hypotheses used above to reconstruct the expected theorem.
        from audit_packing import Statement
        body=self.body(Statement.read(self,path))
        for _ in self.chosen:
            assert body>0 and self.nodes[body][0]=='E'
            body=self.nodes[body][2]
        for _ in self.footprint():body=self.pair(body)[1]
        for _ in range(3):body=self.after(body)
        _,numbers,part=self.unpair(body,3)
        assert numbers==self.conj(*self.numerical())
        while part<0 and self.nodes[-part][0]=='E':part=self.body(part)
        rest=self.unpair(part,8)[-1]
        for _ in range(self.remaining):rest=self.tail(rest)
        assert rest==self.wphp
        print(f'The final implication has {self.remaining} hypotheses before the exact free-relation collision matrix.')

    def column_width(self):return self.double(self.double(self.double(self.one)))

    def project(self,t,h,j,a,x):
        i,p=self.variables(2941,2)
        pos=self.add(self.mul(self.cols,i),j) if t.big else i
        width=self.column_width() if t.big else t.b
        addr=self.add(self.mul(width,p),i)
        bit=self.shared.bit(self.codes,a,addr)
        value=self.some(p,self.inc(h),self.both(self.sizing.place(p,h),bit))
        test=self.shared.iff(self.shared.bit(t.N,x,pos),value)
        if t.big:test=self.imp(self.lt(pos,t.b),test)
        return self.every(i,t.b,test)

    def transform(self,part):
        src=super().transform(part)
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R' and self.free[args[0]] & {6553,6557}:
                loc,x=args
                _,base,a=self.nodes[loc]
                _,out,offset=self.nodes[base]
                _,row,_=self.nodes[offset]
                if out==self.big.out:
                    t=self.big
                    _,q,j=self.nodes[row]
                    h=self.nodes[q][1]
                else:
                    t,h,j=self.little,row,None
                assert k==t.project(h,j,a,x)
                return self.project(t,h,j,a,x)
            return self.mk(op,*map(visit,args))
        result=visit(src)
        assert not self.free[abs(result)] & {6553,6557}
        return result


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
