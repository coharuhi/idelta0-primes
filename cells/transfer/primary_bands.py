"""Sum each monic band by columns and evaluate the total by adjoining rows."""
from primary_rows import Incidence,mark,leading,Book,Applied
from children import CopyRows
from short import *


class BandTotals(Incidence):
    def entry(self,d,j):
        return Indicator(self.C,lambda i:mark(self.m,add(d,i),j))

    def matrix(self):
        C=self.C
        d,j,n=vs(4150,3)
        self.hit_laws=C.sum('multiples at each primary label',[d,j],self.lm,self.entry(d,j))
        self.hit=C.family(self.hit_laws)
        C.height(pa(15,self.m),2)
        weights=CopyRows(C,lambda j:self.hit(d,j),self.m,n)
        self.total_laws=C.sum('sum of primary columns',[d,n],self.lw,weights,1)
        self.total=C.family(self.total_laws)

    def difference_row(self,d,i,li):
        C=self.C
        before,after=self.total(d,i),self.total(d,suc(i))
        row=self.row(add(d,i))
        def direction(forward):
            def local(j,lj,done):
                col=self.hit(d,j)
                bit0=self.entry(d,j)
                def got(x,y):
                    def step(z):
                        exact=col.step(i,li,y,x,z)
                        return done([y,x,z],same_le(exact if forward else flip(exact)))
                    return bit0.pick(i,step)
                return read([(col,i,V(4155)),(col,suc(i),V(4156))],got)
            def terms(y,x,z):return (y,add(x,z)) if forward else (add(x,z),y)
            return linear(C,self.width,[after,before,row],terms,local)
        up,down=direction(True),direction(False)
        vals=[c.given(self.width,v) for c,v in zip([after,before,row],vs(4157,3))]
        return claim(vals,D.anti(take(up,*vals),take(down,*vals)))

    def evaluate(self):
        C,b=self.C,self.b
        k,d,i,z=vs(4161,4)
        dm,top=given([LE(d,self.m),b.place(k,d)])
        dd=law(self.power,k,d,top)
        pd=proj(dd,0)
        def first(xs):
            return self.empty_total(d,k,xs[0])
        def advance(lt,prev,old,now):
            g=add(d,i)
            tail=self.row(g)
            low=D.in_sum(d,i)
            pos=lt_le(pd,low)
            below=lt_le(D.add_l(d,lt),plus_bounds(dm,dm))
            lead=pack(dd,low,D.add_l(d,lt))
            row=law(self.degree,g,d,under(dm),pos,below,lead)
            diff=self.difference_row(d,i,lt_le(lt,dm))
            def got(y):
                at_degree=take(row,y)
                known=b.same_log(d,pd,z,parts(at_degree,[0,1]),k,parts(top,[0,1]))
                count=take(diff,now[0],old[0],y)
                return combine(count,lift(prev,lambda a:add(a,z)),lift(known,lambda a:add(mul(i,k),a)),
                               C.norm(add(mul(i,k),k),mul(suc(i),k)))
            return read([(tail,self.width,z)],got)
        answer=induct(d,i,4165,lambda i:[(self.total(d,i),self.width)],
                      lambda i,x:EQ(x,mul(i,k)),first,advance)
        return close([k,d],[dm,top],answer)

    def empty_total(self,d,k,A):
        # Every column has prefix zero when the band has no rows yet.
        j=V(4167)
        col=self.total(d,W.Z)
        def first(xs):return col.zero(xs[0])
        def step(lt,prev,old,now):
            source=self.hit(d,j)
            def value(t):
                eq=col.step(j,lt,now[0],old[0],t)
                return combine(eq,lift(source.zero(t),lambda x:add(old[0][0],x)),pa(1,old[0][0]),prev)
            return read([(source,W.Z,V(4168))],value)
        zero=induct(self.width,j,4169,lambda j:[(col,j)],lambda j,x:EQ(x,W.Z),first,step)
        return trans(take(zero,A),flip(mul0(k)))

    def bands_total(self):
        self.rows()
        self.matrix()
        self.mass=self.evaluate()
        stats('monic band total equals size times degree')


def demo(C):
    b=Book(C.kit/'capacity.lk')
    v=V(4180)
    m=sq(sq(C.H))
    two,top=given([LE(twice(W.O),m),b.place(v,m)])
    t=BandTotals(C,b,v,two,top)
    t.bands_total()
    return close([v],[two,top],pack(t.hit_laws,t.total_laws,t.mass))


if __name__=='__main__':export(demo,*sys.argv[1:],sums=Applied)
