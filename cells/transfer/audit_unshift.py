"""Audit the two directions of relabelling and the common slice index."""
from audit_menu import Audit as Previous
import sys


class Audit(Previous):
    def long_entry(self,k,h,y):
        g,a,z=self.variables(6840,3)
        r,v,s=self.variables(4600,3)
        ex,each,imp=self.some,self.every,self.imp
        R,add,N=self.rel,self.add,self.limit
        def injection(tag,src,dst):
            def used(t,b):return ex(r,t,R(add(tag,r),b))
            fresh=ex(v,N,self.both(R(add(tag,s),v),-used(s,v)))
            return each(s,N,imp(R(src,s),fresh)),each(z,N,imp(used(N,z),R(dst,z)))
        facts=self.conj(*injection(a,k,g),
                        *injection(add(a,N),add(g,self.P),add(k,self.P)),
                        super().long_entry(g,h,y))
        return ex(g,self.codes,ex(a,self.codes,facts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
