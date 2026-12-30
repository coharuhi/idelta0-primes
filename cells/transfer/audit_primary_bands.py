"""Reconstruct the two layers of counters and evaluate the final prefix."""
from audit_primary_rows import Audit as Previous
import sys


class Audit(Previous):
    def columns(self,laws):
        d,j=self.variables(4150,2)
        weight=lambda i,y:self.bit(self.mark(self.add(d,i),j),y)
        return self.counter('column incidences',laws,[d,j],self.p,self.one,weight)

    def claim(self,part):
        columns,totals,result=self.unpair(part,3)
        hit=self.columns(columns)
        d,j,n=self.variables(4150,3)
        weight=lambda i,y:hit(n,y,d,i)
        total=self.counter('monic band totals',totals,[d,n],self.width,self.p,weight)
        k,d=self.variables(4161,2)
        x,=self.variables(4165,1)
        read=self.every(x,self.B,self.imp(total(self.width,x,d,d),self.eq(x,self.mul(d,k))))
        assert result==self.close([k,d],[self.le(d,self.p),self.place(k,d)],read)
        print('The incidence total in each dyadic band is its size times its degree.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
