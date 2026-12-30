"""Count through each long test's XOR shift without any label columns."""
from indexed import Indexed
from menu import Menu
from dyadic import Powers
from xor_shift import Bits,Transfer
from slices import *


class Shifted(Indexed):
    def prepare_records(self):
        s=self.sample
        self.power=law(Powers(s.b).least(),s.w,self.D,s.top)
        self.compare=Transfer(self.C,Bits(self.C),self.plain)
        self.shift_lemma=self.compare.lemma()
        stats('count through arbitrary dyadic XOR shifts')

    def injections(self,a,k,g):
        self.compare.bits.use_binary()
        points=self.compare.points
        return [points(self.D,a,k,g),points(self.D,a,add(g,self.P),add(k,self.P))]

    def record_args(self):
        args=super().record_args()
        args[1]=(V(6841),self.D)
        return args

    def long_entry(self,k,h,y):
        g,a=vs(6840,2)
        facts=conj(*self.injections(a,k,g),Menu.long_entry(self,g,h,y))
        return some([(g,self.C.codes),(a,self.D)],facts)

    def decode_entry(self,gain,k,h,data,bad):
        g,a=vs(6843,2)
        n=self.D
        def assigned(lg,la,facts):
            forward,back,ledger=split(facts,3)
            def through(src,dst,point):
                return law(self.shift_lemma,n,a,src,dst,pa(15,n),self.power,point)
            low=through(k,g,forward)
            high=through(add(g,self.P),add(k,self.P),back)
            return self.transfer_excess(gain,g,h,low,high,ledger,bad)
        return wrap_ex(data,[g,a],assigned)


def prove(C):
    t=Shifted(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
