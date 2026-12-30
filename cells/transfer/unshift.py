"""Remove each seed's private XOR offset before applying the long
polynomial argument. Only the two directed hit injections are needed.
"""
from menu import Menu
from slices import *
from labels import new_labels,used


class Unshift(Menu):
    def long_entry(self,k,h,y):
        g,a,z=vs(6840,3)
        n=self.D
        def injection(tag,src,dst):
            slots=new_labels(tag,n,n,lambda i:probe(self.C,src,i))
            legal=Ball(z,n,IF(used(tag,n,z),probe(self.C,dst,z)))
            return slots,legal
        facts=conj(*injection(a,k,g),
                   *injection(add(a,n),add(g,self.P),add(k,self.P)),
                   super().long_entry(g,h,y))
        return some([(g,self.C.codes),(a,self.C.codes)],facts)

    def decode_entry(self,gain,k,h,data,bad):
        g,a=vs(6843,2)
        n=self.D
        # The mask injection proof works for every short rectangle.
        view=copy(self)
        view.L,view.ll,view.tests=n,pa(15,n),self.plain
        def assigned(lg,la,facts):
            left1,left2,right1,right2,ledger=split(facts,5)
            low=view.transport(a,k,g,left1,left2)
            high=view.transport(add(a,n),add(g,self.P),add(k,self.P),right1,right2)
            return self.transfer_excess(gain,g,h,low,high,ledger,bad)
        return wrap_ex(data,[g,a],assigned)

    def transfer_excess(self,gain,g,h,low,high,ledger,bad):
        n=self.D
        budget=twice(mul(self.p,self.err))
        x,y,v,w=vs(6845,4)
        def opened(bx,by,prem):
            gx,gy,beyond=split(prem,3)
            def lift(A,B):
                lo=take(low,(x,bx,gx),A)
                hi=take(high,B,(y,by,gy))
                # x<=v, w<=y and y+budget<x imply w+budget<v.
                room=hyp(LE(v,add(w,budget)))
                cap=le_le(lo,le_le(room,D.add_r(hi,budget)))
                strict=prove_by_contra(room.f,cap,beyond)
                return self.exhibit(g,add(g,self.P),n,budget,A,B,strict)
            return read([(self.plain(g),n,v),(self.plain(add(g,self.P)),n,w)],lift)
        translated=wrap_ex(bad,[x,y],opened)
        stats('transfer the excess to direct row order')
        return self.long_result(gain,h,ledger,translated,source=g)


def prove(C):
    t=Unshift(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
