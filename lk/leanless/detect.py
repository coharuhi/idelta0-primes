"""Use the matrix bound to supply an isolated coordinate. Advice may be
accepted by many candidates. The primitive proof handles ambiguity itself.
"""
from common import *
from leanless.clock import law
from leanless.tiny import vs,some
from leanless import interval as I, stripes as T, sampler as S, matrix as L
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


class Isolation:
    def __init__(self,certificate,accept,A,c):
        self.accept=accept
        self.n=A
        self.c=c
        self.digits=V(2284)
        self.P,self.W,d,r,*tags=vs(2240,17)
        self.tags=tags
        self.params=[self.P,self.W,d,r,self.digits]
        self.bound=at(certificate,self.P,self.W,d,r,*tags)
        th=self.bound.f
        hs=[]
        for _ in range(8):
            f0,th=W.expr[th][1:]
            hs.append(-f0)
        self.given=[hs[0],hs[1],-th]
        j=V(2270)
        atom=-W.expr[-hs[6]][2]
        charge=W.expr[atom][2]
        z=V(2285)
        self.fc=Ball(j,self.P,Bex(z,A,AND(accept(c,z),IF(-self.only(c,z),charge))))
        self.box=some([(t,self.digits) for t in tags],conj(*hs[2:6],hs[7],self.fc))

    def only(self,c,z):
        w=V(2286)
        return Ball(w,twice(self.n),IF(self.accept(w,z),EQ(w,c)))

    def address(self,c,z):
        return AND(self.accept(c,z),self.only(c,z))

    def disjoint(self,collision):
        x,y,z=vs(2287,3)
        def exact(lx,ly,lz,both):
            a,b,ne=split(both,3)
            eq=law(proj(b,1),x,lx,proj(a,0))
            return absurd(eq,ne,LT(W.Z,W.Z))
        wrong=wrap_ex(hyp(collision),[x,y,z],exact)
        return prove_by_contra(collision,wrong,pa(15,W.Z))

    def exclude(self,fresh):
        j=V(2270)
        z=V(2285)
        def go(*data):
            *parts,vert,each=split(data[-1],6)
            small=hyp(LT(j,self.P))
            def at_coordinate(lz,p):
                good,bill=split(p)
                one=hyp(self.only(self.c,z))
                clash=give(-fresh.f,z,lz,pair(good,one))
                rival=prove_by_contra(one.f,clash,fresh)
                return use(bill,rival)
            rows=intro_all([(j,self.P)],get(inst(each,j,small),z,at_coordinate))
            return apply(self.bound,hyp(self.given[0]),hyp(self.given[1]),*parts,rows,vert)
        cost=wrap_ex(hyp(self.box),self.tags,go)
        return prove_by_contra(self.box,cost,hyp(self.given[2]))


def main(depth):
    I.start(depth,'certs/narrow/detect.lk')
    I.norm,I.adj,I.derive=setup_normal()
    for module in (T,S,L):
        module.Z,module.O,module.M,module.B=W.Z,W.O,I.M,I.B
        module.derive=I.derive
    T.matches=S.matches=I.sums_equal()
    T.blank=I.fixed(False)
    L.transfer=T.transfer(True)
    matrix=L.bound()
    t,l,flat=S.flatten(lambda a,n,c:Isolation(matrix,a,n,c))
    together=pack(I.counts,T.matches,T.blank,L.transfer,matrix,flat)
    combined=gens([I.h,I.B,I.U,I.b,I.M],intros(I.base,together))
    from leanless.padded import enlarge
    from leanless.scale import squares
    xs=vs(1970,4)
    conditions,frame,inputs=enlarge(*xs,depth)
    size=LE(I.M,squares(frame[0],depth))
    proof=law(combined,*frame,I.M,*inputs,hyp(size))
    W.finish(pack(t,l,gens([*xs,I.M],intros([*conditions,size],proof))))
    print('detector',W.total_lines,len(W.expr),flush=True)

if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
