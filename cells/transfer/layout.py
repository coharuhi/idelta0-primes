"""Two orders for a moving mask. The two digit blocks trade significance
while the middle block of physical positions holds the field pair.
"""
from windows import *
from reward import difference as gap_above
from types import SimpleNamespace


class Layout:
    def __init__(self,C,post):
        self.C,self.post=C,post
        self.r,self.pitch,self.w=V(7470),V(7430),V(4903)
        r,p,w=self.r,self.pitch,self.w
        self.shape,self.small=given([EQ(add(p,r),w),LE(r,p)])
        # Each pair of partitions is given by its four endpoints.
        self.physical=[W.Z,r,p,w]
        self.numeric=[W.Z,r,twice(r),w]
        self.order=[1,2,0] if post else [0,2,1]

    def segment(self,i):
        j=self.order[i]
        return (*self.physical[i:i+2],*self.numeric[j:j+2])

    def pieces(self,t,b):
        for i in range(3):
            a,A,c,B=self.segment(i)
            yield conj(LE(a,t),LT(t,A),LE(c,b),LT(b,B),EQ(add(t,c),add(b,a)))

    def position(self,t,b):
        l,m,r=self.pieces(t,b)
        return OR(l,OR(m,r))

    def orient(self,x,y,inv):
        return self.position(y,x) if inv else self.position(x,y)

    def partition(self,inv):
        r,p,w=self.r,self.pitch,self.w
        if inv:
            return self.numeric,[D.in_sum(r,r),right(self.shape,D.add_r(self.small,r))]
        return self.physical,[self.small,right(self.shape,D.in_sum(p,r))]

    def total(self,inv):
        C=self.C
        x,y,h=vs(7471,3)
        ends,_=self.partition(inv)
        _,steps=self.partition(not inv)
        last=[le_le(*steps),steps[1],pa(15,self.w)]
        target=Bex(y,self.w,self.orient(x,y,inv))
        def band(k,lo,hi):
            i=self.order.index(k) if inv else k
            a,A,c,B=self.segment(i)
            if inv:a,A,c,B=c,B,a,A
            def size(t):return add(self.pitch,self.r) if t==self.w else t
            width=C.norm(add(size(A),c),add(size(B),a))
            if A==self.w:width=trans(lift(flip(self.shape),lambda z:add(z,c)),width)
            if B==self.w:width=trans(width,lift(self.shape,lambda z:add(z,a)))
            def found(d,e):
                b=add(c,d)
                eq=trans(lift(flip(e),lambda z:add(z,c)),C.norm(add(add(a,d),c),add(b,a)))
                fail=hyp(LE(B,b))
                over=C.derive(A,x,fail,same_le(e),same_le(width))
                upper=prove_by_contra(fail.f,hi,over)
                start=D.in_sum(c,d)
                piece=pack(start,upper,lo,hi,flip(eq)) if inv else pack(lo,hi,start,upper,eq)
                l,m,r=self.pieces(b,x) if inv else self.pieces(x,b)
                if i==0:proof=ors(piece,OR(m,r))
                else:proof=ors(ors(piece,r if i==1 else m,i==1),l,False)
                bound=lt_le(upper,last[i if inv else self.order[i]])
                return give(target,b,bound,proof)
            return gap_above(lo,h,found)
        lt=hyp(LT(x,self.w))
        def later(lo):
            return decide(LT(x,ends[2]),lambda hi:band(1,lo,hi),lambda m:band(2,m,lt))
        result=decide(LT(x,ends[1]),lambda hi:band(0,pa(5,x),hi),later)
        return intro_all([(x,self.w)],result)

    def unique(self,inv):
        x,y,z=vs(7471,3)
        def use_bands(t,fn):
            p=hyp(self.orient(x,t,inv))
            l,m,r=self.pieces(t,x) if inv else self.pieces(x,t)
            def one(i,f):
                u,v,h,k,e=split(hyp(f),5)
                return fn(self.order[i],h,k,flip(e)) if inv else fn(i,u,v,e)
            return cases(p,one(0,l),cases(hyp(OR(m,r)),one(1,m),one(2,r)))
        ends,steps=self.partition(inv)
        def compare(i,u,v,e):
            def other(j,h,k,f):
                if i==j:
                    a=ends[i]
                    eq=combine(pa(3,a,y),flip(e),f,pa(3,z,a))
                    return cancel_left(eq,y,z)
                before,after=(v,h) if i<j else (k,u)
                if abs(i-j)==2:before=lt_le(before,steps[0])
                return absurd(before,after,EQ(y,z))
            return use_bands(z,other)
        eq=use_bands(y,compare)
        return close([x,y,z],[self.orient(x,y,inv),self.orient(x,z,inv)],eq)

    def laws(self):
        return pack(self.total(False),self.unique(False),self.total(True),self.unique(True))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    C=SimpleNamespace()
    C.norm,C.adj,C.derive=setup_normal()
    l,r=Layout(C,False),Layout(C,True)
    finish(close([l.r,l.pitch,l.w],[l.shape,l.small],pair(l.laws(),r.laws())))


if __name__=='__main__':prove(*sys.argv[1:])
