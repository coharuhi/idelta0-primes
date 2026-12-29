"""Appending a block of m shifts. One tape holds the whole rectangular array.
The least extension has a bounded graph, even if some unused digits are free.
"""
from leanless.smooth.contract import *


def optimum(f,L,t,lt,h,fn,maximum=False):
    from base import extremum
    return extremum(f,L,t,lt,h,fn,maximum)


def minimum(f,L,t):
    y=V(687)
    return AND(f(t),Ball(y,L,IF(f(y),LE(t,y))))


def least(f,L,t,lt,h,goal):
    y,x=vs(687,2)
    def got(v,lv,p,best):
        low=intro_all([(y,L)],intro(f(y),best(y,hyp(LT(y,L)),hyp(f(y)))))
        return give(goal,v,lv,pair(p,low))
    return optimum(f,L,t,lt,h,got)


def least_same(lx,ly,px,py):
    x,y=D.data(lx)[0],D.data(ly)[0]
    return D.anti(law(proj(px,1),y,ly,proj(py,0)),law(proj(py,1),x,lx,proj(px,0)))


class Lists:
    def __init__(self,T,n,m):
        self.T,self.n,self.m=T,n,m
        self.B,self.size=T.b,T.size
        self.pn,self.pm,self.nb,self.mh=given([LT(W.Z,n),LT(W.Z,m),LE(n,T.b),LE(m,T.h)])
        self.conditions=[self.pn,self.pm,self.nb,self.mh]
        self.norm,self.adj,self.derive=setup_normal([T.h,T.b,T.u,T.r,n,m])

    def index(self,t,u):return code(self.m,t,u)

    def array(self,c,t,u,y):return self.T.read(c,suc(self.index(t,u)),y)

    def data(self,s,u,y):return self.T.read(s,suc(u),y)

    def fits(self,i):return LE(mul(self.m,suc(i)),self.T.h)

    def ext(self,c,s,i,e):
        t,u,y=vs(690,3)
        B,m=self.B,self.m
        earlier=every([(t,i),(u,m),(y,B)],IF(self.array(c,t,u,y),self.array(e,t,u,y)))
        more=every([(u,m),(y,B)],IF(self.data(s,u,y),self.array(e,i,u,y)))
        return AND(earlier,more)

    def extended(self,c,s,i,e):
        return minimum(lambda q:self.ext(c,s,i,q),self.size,e)

    def bounds(self,li,lu,fit):
        z=self.index(D.data(li)[0],D.data(lu)[0])
        b=pair_bound(self.m,D.data(li)[0],D.data(lu)[0],D.data(li)[1],self.pm,li,lu)
        return b,add_lt(lt_le(b,fit),W.O)

    def proof(self):
        T,m,lim,B=self.T,self.m,self.size,self.B
        c,s,i,e=vs(693,4)
        t,u,y=vs(690,3)
        a,z,b,j,v,w=vs(697,6)
        lc,ls,fit=given([LT(c,lim),LT(s,lim),self.fits(i)])
        N=mul(m,suc(i))
        def cell(k,y):
            return some([(a,suc(i)),(z,m)],conj(EQ(k,self.index(a,z)),
                             IF(LT(a,i),self.array(c,a,z,y)),IF(EQ(a,i),self.data(s,z,y))))
        def exists(k,lk,x,fn):
            def got(la,lz,eq):
                la0=D.under(m,k,self.pm,a,z,lz,eq)[0]
                small=prove_by_contra(LE(suc(i),a),lk,le_le(D.times_l(self.pm,hyp(LE(suc(i),a))),la0))
                def result(lx,old,last):
                    p=put(cell(k,x),[(a,small),(z,lz)],pack(eq,old,last))
                    return fn(lx,p)
                def before(lt):
                    def it(lx,val):
                        impossible=reject(H(flip(hyp(EQ(a,i))),lt),self.data(s,z,x))
                        return result(lx,intro(LT(a,i),val),intro(EQ(a,i),impossible))
                    return get(T.at(lc,self.bounds(small,lz,fit)[1]),x,it)
                def tail(same):
                    def it(lx,val):
                        impossible=reject(L(same,hyp(LT(a,i))),self.array(c,a,z,x))
                        return result(lx,intro(LT(a,i),impossible),intro(EQ(a,i),val))
                    return get(T.at(ls,add_lt(lt_le(lz,self.mh),W.O)),x,it)
                return with_le(D.from_succ(a,i,small),before,tail)
            return wrap_ex(law(D.div,m,self.pm,k),[a,z],got)
        all0=T.comprehension(N,fit,cell,exists,710)
        goal=Bex(e,lim,self.extended(c,s,i,e))
        def ready(le,body):
            rows=proj(body,1)
            lu,ly=given([LT(u,m),LT(y,B)])
            def part(t0,lt0,lt):
                k=self.index(t0,u)
                lk,_=self.bounds(lt0,lu,fit)
                f=self.array(c,t0,u,y) if lt else self.data(s,u,y)
                def read(lv,entry):
                    head,rest=split(entry)
                    def decode(la,lz,eq,old,last):
                        qa,qz=parts_equal(m,self.pm,t0,u,a,z,lu,lz,eq)
                        if lt:
                            found=use(old,L(qa,lt))
                            found=rw(flip(qa),lambda j:self.array(c,j,z,v),found)
                            val=rw(flip(qz),lambda j:self.array(c,t0,j,v),found)
                            same=T.same(lc,self.bounds(lt0,lu,fit)[1],lv,ly,val,hyp(f))
                        else:
                            val=rw(flip(qz),lambda j:self.data(s,j,v),use(last,flip(qa)))
                            same=T.same(ls,add_lt(lt_le(lu,self.mh),W.O),lv,ly,val,hyp(f))
                        return rw(same,lambda j:self.array(e,t0,u,j),head)
                    return peel(rest,[a,z],3,decode)
                return intro_all([(u,m),(y,B)],intro(f,get(inst(rows,k,lk),v,read)))
            lt=hyp(LT(t,i))
            before=intro_all([(t,i)],part(t,lt_trans(lt,at(D.gt,i)),lt))
            more=part(i,at(D.gt,i),None)
            return least(lambda q:self.ext(c,s,i,q),lim,e,le,pair(before,more),goal)
        self.available=close([c,s,i],[lc,ls,fit],get(all0,e,ready))
        return self


def test():
    start('lists')
    T=Tape(vs(650,4))
    n,m=vs(654,2)
    S=Lists(T,n,m).proof()
    finish(close([*T.pars,n,m],[*T.assumptions,*S.conditions],S.available))


if __name__=='__main__':test()
