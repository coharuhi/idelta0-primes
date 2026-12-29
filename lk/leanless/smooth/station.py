"""Discharge the eight table assumptions with counts over product samples."""
from leanless.smooth.blocks import *
from leanless.smooth.generic import sample_size,smooth
from leanless.smooth.rounds import Rounds


class Station(Blocks):
    def span(self,c,i,d,w):
        l,x,y,p,q=vs(860,5)
        return every([(l,count_labels(self.n)),(x,self.n),(y,self.n),(p,self.B),(q,self.B)],
            chain(self.done(c,i,d,l,x,p),self.done(c,i,d,l,y,q),LE(p,add(w,q))))

    def column(self,c,i,d,s,l,x,j,p):
        t=V(865)
        return Bex(t,self.size,AND(self.extended(c,s,i,t),
              self.graph([t,suc(i),mul(self.m,d),l,x],mul(d,j),p)))

    def table_for(self,c,i,d,w,r):
        return Table(self.T,self.n,count_labels(self.n),self.m,r,suc(self.M),w,
             lambda l,z,x,a:self.done(c,i,d,l,add(x,z),a),
             lambda s,l,x,j,p:self.column(c,i,d,s,l,x,j,p)).ready()

    def station(self,c,i,d,w,r):
        T,n,m,B=self.T,self.n,self.m,self.B
        U=self.table_for(c,i,d,w,r)
        labels=count_labels(n)
        F,C,V0=U.F,U.C,U.V
        self.U=U
        N=mul(m,d)
        lc,fit,pd,cap,valid,span=self.ports=given([LT(c,self.size),self.fits(i),LT(W.Z,d),LE(N,self.M),
                            self.valid(c,i,d),self.span(c,i,d,w)])
        size=le_le(D.factor(self.pm,d),cap)
        high=le_lt(cap,self.limitB)
        short=le_lt(size,self.limitB)
        l,z,x,a,b,y,v,t,s,j,u,p=vs(300,12)
        Z,O=W.Z,W.O
        rows=[(l,labels),(z,B),(x,n)]
        ll,lz,lx,la,lb,ly,lt=given([LT(h,k) for h,k in [*rows,(a,V0),(b,V0),(y,n),(t,B)]])
        loc=[c,i,d,l,add(x,z)]
        ft=hyp(F(l,z,x,a))
        def total(lq,g):
            bound=le_le(self.cap(loc,d,size,lq,g),size)
            return give(Bex(a,V0,ft.f),a,under(bound),g)
        available=intro_all(rows,get(self.exists(loc,d),a,total))
        def room(q):return lt_le(q,lt0(self.limitB))
        other=hyp(F(l,z,x,b))
        single=intro_all([*rows,(a,V0),(b,V0)],close([],[ft,other],self.same(loc,d,room(la),room(lb),ft,other)))
        second=hyp(F(l,z,y,b))
        r0,r1=vs(866,2)
        def reduce(k,q,v,rv,lq,h):
            move=law(self.rotate,c,i,d,l,Z,k,v,q,valid,size,rv,room(lq))
            def at0(y):return self.done(c,i,d,l,y,q)
            return rw(eq0(v),at0,use(proj(move,0),rw(flip(eq0(k)),at0,h)))
        def turn(lr0,rx,lr1,ry):
            lower=reduce(add(x,z),a,r0,rx,la,ft)
            upper=reduce(add(y,z),b,r1,ry,lb,second)
            return law(span,l,ll,r0,lr0,r1,lr1,a,room(la),b,room(lb),lower,upper)
        both=get(law(self.rm,n,add(x,z),self.pn),r0,lambda lr0,rx:
                  get(law(self.rm,n,add(y,z),self.pn),r1,lambda lr1,ry:turn(lr0,rx,lr1,ry)))
        gap=intro_all([*rows,(y,n),(a,V0),(b,V0)],close([],[ft,second],both))
        rx,rz,start=move0=given([red(n,add(x,v),y),red(n,add(z,v),t),F(l,z,y,a)])
        def at0(v0):return self.done(c,i,d,l,v0,a)
        m1=law(self.rotate,c,i,d,l,z,add(x,v),y,a,valid,size,rx,room(la))
        m2=law(self.rotate,c,i,d,l,x,add(z,v),t,a,valid,size,rz,room(la))
        reduced=use(proj(m1,1),rw(pa(3,y,z),at0,start))
        equal=self.norm(add(z,add(x,v)),add(x,add(z,v)))
        moved=use(proj(m2,0),rw(equal,at0,reduced))
        turn0=gen(v,intro_all([*rows,(y,n),(t,B),(a,V0)],close([],move0,moved)))
        base=[(s,T.size),(l,labels),(x,n)]
        ls,lp,lu=given([LT(s,T.size),LT(p,B),LT(u,B)])
        old=hyp(C(s,l,x,j,p))
        I,J=vs(868,2)
        def row(I):return [I,suc(i),N,l,x]
        def have(lI,eI):
            def got(lp,ff):
                spot=give(old.f,I,lI,pair(eI,ff))
                return give(Bex(p,B,old.f),p,lp,spot)
            return get(self.exists(row(I),mul(d,j)),p,got)
        exists=intro_all([*base,(j,suc(m))],get(law(self.available,c,s,i,lc,ls,fit),I,have))
        other=hyp(C(s,l,x,j,u))
        def align(arg,offset,fn):
            def head(lI,data):
                eI,gi=split(data)
                def tail(lJ,more):
                    eJ,gj=split(more)
                    same=least_same(lJ,lI,eJ,eI)
                    ff=rw(same,lambda r:self.graph(row(r),mul(d,offset),u),gj)
                    return fn(lI,proj(eI,0),gi,ff)
                return get(arg,J,tail)
            return get(old,I,head)
        unique=intro_all([*base,(j,suc(m)),(p,B),(u,B)],close([],[old,other],
            align(other,j,lambda _1,_2,gi,gj:self.same(row(I),mul(d,j),lp,lu,gi,gj))))
        empty=hyp(C(s,l,x,Z,p))
        def zero(lI,body):
            return self.init0(row(I),lp,rw(pa(9,d),lambda r:self.graph(row(I),r,p),proj(body,1)))
        init=intro_all([*base,(p,B)],intro(empty.f,get(empty,I,zero)))
        lj=hyp(LT(j,m))
        read=hyp(self.data(s,j,z))
        new=hyp(C(s,l,x,suc(j),u))
        def add0(lI,ext,gi,gj):
            return law(self.block,c,i,d,l,x,s,j,z,I,p,a,u,lc,ls,lI,fit,pd,short,high,ext,valid,
                    lj,lz,read,cap,lp,room(la),lu,gi,ft,gj)
        inc=intro_all([*base,(j,m),(z,B),(a,V0),(p,B),(u,B)],close([],[read,ft,old,new],align(new,suc(j),add0)))
        self.supplied=[check(h.f,res) for h,res in zip(U.assumptions,[available,single,gap,turn0,exists,unique,init,inc])]
        self.parameters=[c,i,d,w,r]
        return self


def test(depth):
    raw=build_count('station',depth)
    T=Tape(vs(650,4))
    n,m,M=vs(654,3)
    S=make(T,n,m,M,raw,depth,Station).station(*vs(875,5))
    finish(close([*T.pars,n,m,M,*S.parameters],[*T.assumptions,*S.conditions,S.dy,*S.ports],pack(*S.supplied)))


if __name__=='__main__':test(int(sys.argv[1]))
