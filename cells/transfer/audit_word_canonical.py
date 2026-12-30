"""Rebuild both minimality assumptions and their common conclusion."""
from audit_competitors import *
from audit_canonical_edit import canonical


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    v=Competitors(a,BitSyntax(a),*a.variables(3053,5))
    m,w,x=a.variables(3199,3)
    q,=a.variables(3008,1)
    hs=[a.lt(a.zero,w),a.le(a.mul(w,a.inc(m)),a.mul(v.v,v.c)),
        canonical(a,v.bits,v.U,m,w,x)]
    brief=a.close([m,w],hs,v.canonical(x))
    def good(u):return a.both(a.lt(a.zero,u),v.packed(a.rel,u))
    long=a.imp(a.both(good(x),-a.some(q,x,good(q))),v.canonical(x))
    claim=a.close([v.c,v.v,v.U,x],[a.lt(a.zero,v.v)],a.both(brief,long))
    assert a.read(sys.argv[1])==claim
    print('Both kinds of least code are canonical among the full coefficient vectors.')
