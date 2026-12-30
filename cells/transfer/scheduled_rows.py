"""Close the local merge with the computed schedule of earlier readings."""
from changes import Changes
from schedule import Schedule,Products,Stored,Palette,Bits
from short import *


class Scheduled:
    def prepare_selector(self,C,f):
        s=Stored(C.kit)
        k,B,field=vs(8120,3)
        p,q,r=sq(sq(C.H)),sq(f.K),V(7470)
        cls=getattr(self,"products_type",Products)
        products=cls(s,p,q,r,B,k,field,hyp(s.b.place(r,q)),hyp(s.b.place(k,B)))
        palette=getattr(f,"palette_type",Palette)(C,f.N,f.tags)
        a=f.select=Schedule(C,s,f.N,f.Q,V(4902),f.select.base,palette,products,V(7430))
        a.initialize(Bits(C))
        a.apart_rule=a.apart()
        stats('separate survivors by their actual earlier readings')

    def merge_inputs(self):return []

    def read_data(self,body):return body,self.readable,None

    def sample_at(self,j,lj,u,lu,ready):
        s=self.sample
        x=self.args0[0]
        v=self.stages.grid(self.T0,W.Z,'plain')
        word=s.encode(s.X,s.h,s.topX,self.separator,lambda t:v.direct(t,u),*vs(2784,4))
        # The older row table had an address parameter. The present
        # incidence formula is independent of it, so zero suffices.
        return get(word,x,lambda lx,data:ready(lx,parts(s.topX,[0,0]),proj(data,0)))

    def local_conditions(self,j,lj,lt,lb,power,actual,parent,local):
        x,b,t=self.args0
        change=self.changes
        u,c,d,y=vs(7907,4)
        h=V(8095)
        z=add(self.old_index(u,c),d)
        word=hyp(self.windows.ordered(j,z,x,y))
        same=law(change.before(),j,t,x,y,z,h,lj,power,word)
        args=[(u,self.P),(c,self.q),(d,self.q),(y,self.sample.X)]
        before=intro_all(args,intro(word.f,intro_all([(h,self.cells.N)],same)))
        s,d,y,h=vs(7913,4)
        ls,ld=given([LT(s,self.S),LT(d,self.q)])
        order=hyp(self.other.ordered(j,add(mul(s,self.q),d),x,y))
        step=law(change.after(),j,t,x,y,s,d,h,lj,power,ls,ld,order)
        args=[(s,self.S),(d,self.q),(y,self.sample.X)]
        after=intro_all(args,intro(order.f,intro_all([(h,self.cells.N)],step)))
        return pair(check(self.pre_kept(j),before),check(self.post_kept(j),after))

    def extract_conditions(self,j,facts,final,power):
        pre,post,regular=super().extract_conditions(j,facts,final,power)
        return [pre,post,cut(power,regular)]

    def complete(self,proof):
        a=self.cells.select
        self.changes=Changes(a,self.bits,self.windows,self.other,self.headroom)
        result=super().complete(proof)
        return cut(self.changes.pitch(),result)
