"""One irreducible in [p,2p) is the only remaining condition."""
from audit_short_assignment_merge import Audit as Previous
from audit_binary_field import Polynomials,renamed
import sys


class Audit(Previous):
    remaining=1

    def transform(self,part):
        f,=self.variables(3973,1)
        poly=Polynomials(self,f,self.p)
        needed=self.some(f,self.double(self.p),self.both(self.le(self.p,f),poly.irreducible(f)))
        return self.imp(renamed(self,needed),self.wphp)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
