"""Audit the exact number of monic multiples for each active column."""
from audit_primary_bands import Audit as Previous
from audit_binary_field import renamed
import sys


class Audit(Previous):
    def claim(self,part):
        columns,result=self.pair(part)
        hit=self.columns(columns)
        j,f,i,e,c,d=args=self.variables(4250,6)
        z,=self.variables(4261,1)
        p=self.poly
        gs=[self.lt(f,self.double(self.p)),self.lt(i,self.p),p.slot(self.p,j,f,i),
            renamed(self,p.label(f,i)),p.leading(f,e),p.dy(c),self.eq(self.mul(e,c),d),
            self.le(d,self.p),p.dy(d)]
        target=self.every(z,self.B,self.imp(hit(d,z,d,j),self.eq(z,c)))
        assert result==self.close(args,gs,target)
        print('The column count in the band beginning at d equals c when ec=d.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
