"""Verify the low-bit condition, including both copies and the equal case."""
from audit_column_polynomial import *


class Multiplier(Columns):
    def signal(self,u,w,i):
        a=self.a
        z,=a.variables(3140,1)
        return a.some(z,self.p,a.both(self.ops.raw(u,w,z),self.bits.bit(self.p,z,i)))

    def test(self,x,y,u,i):return self.bits.iff(self.signal(x,u,i),self.signal(y,u,i))

    def token(self,x,y,u,r,post):
        a,b=self.a,self.bits
        i,=a.variables(3142,1)
        low=b.bit(self.p,r,a.zero)
        eq=self.test(x,y,u,i)
        table=a.every(i,self.v,b.iff(b.bit(self.p,r,i),-eq if post else eq))
        data=a.both(table,-low if post else low)
        if post:return a.both(-a.eq(x,y),data)
        return a.both(a.imp(a.eq(x,y),a.eq(r,u)),a.imp(-a.eq(x,y),data))

    def tokens(self):
        a,p=self.a,self.p
        z,x,y,u,w,r=a.variables(3143,6)
        def exists(post):return a.some(z,p,self.token(x,y,u,z,post))
        availability=a.imp(self.test(x,y,u,a.zero),a.both(exists(False),a.imp(-a.eq(x,y),exists(True))))
        def rule(post):return a.close([],[self.token(x,y,s,r,post) for s in (u,w)],a.eq(u,w))
        distinct=a.imp(self.token(x,y,u,r,False),-self.token(x,y,w,r,True))
        rules=a.every(w,p,a.every(r,p,a.conj(rule(False),rule(True),distinct)))
        return self.ops.each([x,y,u],p,a.both(availability,rules))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    v=Multiplier(a,BitSyntax(a),*a.variables(3053,5))
    hs=[a.lt(a.zero,v.v),v.bits.place(v.v,v.p),v.ops.axioms(),v.ops.xor(v.v)]
    assert a.read(sys.argv[1])==a.close([v.v,v.p],hs,v.tokens())
    print('The multiplier labels are injective in each copy and disjoint between copies.')
