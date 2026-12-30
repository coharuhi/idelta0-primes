"""Recognize the binary shift between the two explicit radix formulas."""
from audit_place_products import Audit,Syntax
import sys


def statement(a):
    w=Audit(a)
    g,d,i=a.variables(7980,3)
    N,n,q,r=a.variables(7985,4)
    shifted=a.add(r,i)
    z=a.add(a.mul(g,q),d)
    eq=w.iff(w.bit(N,z,shifted),w.bit(N,g,i))
    rule=a.close([g,d,i],[a.lt(d,q),a.lt(shifted,n)],eq)
    return a.close([N,n,q,r],[w.place(n,N),w.place(r,q)],rule)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==statement(a)
    print('All higher digits after appending the low digit confirmed.')
