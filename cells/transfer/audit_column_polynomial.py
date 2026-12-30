"""Rebuild the canonical fit test and the root cover used by the rank proof."""
from audit_root_cover import *
from audit_canonical_edit import canonical


class Columns(Covers):
    def column(self,m,u):
        a=self.a
        return lambda j,i:a.both(a.lt(j,a.inc(m)),self.digit(u,j,i))

    def bit(self,src,x,i):
        a=self.a
        z,=a.variables(3127,1)
        val=self.evaluate(src,x,z)
        return a.some(z,self.p,a.both(val,self.bits.bit(self.p,z,i)))

    def matches(self,m,j,u,x,s):
        a=self.a
        i,=a.variables(3027,1)
        valid=canonical(a,self.bits,self.U,m,self.v,u)
        bit=self.bit(self.column(m,u),x,i)
        return a.both(valid,a.every(i,self.v,self.bits.iff(self.digit(s,j,i),bit)))

    def interpolate(self,m,d):
        a=self.a
        j,u,x,s,w=a.variables(6485,5)
        f,=a.variables(6760,1)
        root=a.close([],[self.matches(m,j,y,x,s) for y in (u,w)],self.vanishes(f,x))
        all_hits=a.every(x,self.p,a.every(s,self.U,root))
        cover=a.some(f,self.U,a.both(self.degree(f,d),all_hits))
        separate=a.imp(-a.eq(u,w),cover)
        return a.every(j,self.c,a.every(u,self.U,a.every(w,self.U,separate)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    args=a.variables(3053,5)
    vec=Columns(a,BitSyntax(a),*args)
    m,d=a.variables(3131,2)
    hs=[*vec.inputs(),vec.ops.axioms(),vec.ops.xor(vec.v),a.le(a.inc(m),vec.c),a.le(m,d)]
    assert a.read(sys.argv[1])==a.close([*args,m,d],hs,vec.interpolate(m,d))
    print('All common block fits of distinct column codes are covered by one nonzero polynomial.')
