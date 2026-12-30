"""Only the four size conditions precede the irreducible-polynomial conclusion."""
from audit_primary_rows import Audit as Previous
from audit_binary_field import renamed
import sys


class Audit(Previous):
    def inputs(self):return [*super().inputs(),self.lt(self.double(self.one),self.H),self.le(self.v,self.H)]

    def claim(self,part):
        f,=self.variables(3973,1)
        inside=self.both(self.le(self.p,f),self.poly.irreducible(f))
        assert part==renamed(self,self.some(f,self.double(self.p),inside))
        print('The required irreducible exists under the verified frame and size conditions.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
