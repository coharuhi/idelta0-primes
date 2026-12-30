"""Independently expand the long reader's block and the later slice target."""
from functools import lru_cache
from audit_width_merge import Audit as Previous
from audit_edit_realize import candidate
from audit_canonical_edit import canonical
import sys


class Audit(Previous):
    remaining=12

    def residual(self,row):
        rest=super().residual(row)
        assert rest[7]==self.value_links()[1] and rest[8]==self.constraints()[1]
        k,y=self.variables(6420,2)
        facts=self.every(y,self.p,self.obligations(self.long_offset(k,y)))
        rest[7]=self.every(k,self.codes,self.imp(self.rel(self.long_mark,k),facts))
        return rest[:8]+rest[9:]

    def evaluation_bit(self,a,y,i):
        return self.rel(self.add(self.fit_base,self.add(self.mul(a,self.p),y)),i)

    def packed_bit(self,j,u,i):
        return self.shared.bit(self.codes,u,self.add(self.mul(self.column_width(),j),i))

    def fit_test(self,j,a,y,u):
        i=self.variables(3027,1)[0]
        m=self.slot_bits
        for _ in range(4):m=self.inc(m)
        valid=canonical(self,self.shared,self.codes,m,self.column_width(),a)
        test=self.shared.iff(self.packed_bit(j,u,i),self.evaluation_bit(a,y,i))
        return self.both(valid,self.every(i,self.column_width(),test))

    def slice_code(self,y,u):
        a,b=self.variables(3028,1)[0],self.variables(3008,1)[0]
        j,i=self.variables(3002,2)
        ref=candidate(self.actual(self.big),j,a)
        cell=self.some(a,self.codes,self.both(ref,self.evaluation_bit(a,y,i)))
        def packed(x):
            hit=self.shared.iff(self.packed_bit(j,x,i),cell)
            table=self.every(j,self.cols,self.every(i,self.column_width(),hit))
            return self.both(self.lt(self.zero,x),table)
        return self.both(packed(u),-self.some(b,u,packed(b)))

    def long_target(self,o,u):
        k,y=self.variables(3029,2)
        row=self.imp(self.eq(o,self.long_offset(k,y)),self.slice_code(y,u))
        return self.every(k,self.codes,self.every(y,self.p,row))

    def transform(self,part):
        src=super().transform(part)
        @lru_cache(None)
        def visit(k):
            if k<0:return -visit(-k)
            op,*args=self.nodes[k]
            if op=='v':return k
            if op=='R':
                loc,u=args
                if self.nodes[loc][:2]==('+',self.valbase):
                    o=self.nodes[self.nodes[loc][2]][1]
                    assert k==self.target(o,u)
                    return visit(self.long_target(o,u))
                if self.nodes[loc][0]=='+' and self.nodes[self.nodes[loc][1]][:2]==('+',self.fit_base):
                    _,head,y=self.nodes[loc]
                    _,_,term=self.nodes[head]
                    _,prefix,_=self.nodes[term]
                    _,left,a=self.nodes[prefix]
                    j=self.nodes[left][1]
                    assert k==self.fit(j,a,y,u)
                    return self.fit_test(j,a,y,u)
            return self.mk(op,*map(visit,args))
        return visit(src)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
