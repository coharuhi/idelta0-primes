"""Reconstruct the top-band labels and the lower bound on their count."""
from audit_primary_rows import Audit as Previous
from audit_binary_field import renamed
import sys


class Audit(Previous):
    def claim(self,part):
        laws,result=self.pair(part)
        f,i=self.variables(4280,2)
        def weight(j,y):
            inside=self.conj(self.poly.slot(self.p,j,f,i),renamed(self,self.poly.label(f,i)),self.le(self.p,f))
            event=self.some(f,self.double(self.p),self.some(i,self.p,inside))
            return self.bit(event,y)
        top=self.counter('top primary labels',laws,[],self.width,self.one,weight)
        z,=self.variables(4299,1)
        assert result==self.every(z,self.B,self.imp(top(self.width,z),self.le(self.p,z)))
        print('At least m distinct primary labels have a divisor in the top band.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
