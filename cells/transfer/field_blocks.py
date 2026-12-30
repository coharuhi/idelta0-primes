"""Store a rectangular family of bits, with a marker just above the rectangle."""
from edit_code import *


class Blocks:
    def __init__(self,b,bits,c,v,d,U,entry):
        self.b,self.bits=b,bits
        self.c,self.v,self.d,self.U,self.entry=c,v,d,U,entry
        self.end=mul(v,c)

    def inputs(self):
        return given([LT(W.Z,self.v),self.b.place(self.d,self.U),LT(self.end,self.d)])

    def addr(self,j,i):return add(mul(self.v,j),i)

    def contents(self,k):
        j,i=vs(3000,2)
        data=AND(EQ(k,self.addr(j,i)),self.entry(j,i))
        return OR(EQ(k,self.end),some([(j,self.c),(i,self.v)],data))

    def packed(self,a):
        j,i=vs(3002,2)
        hit=iff(self.bits.bit(self.U,a,self.addr(j,i)),self.entry(j,i))
        return every([(j,self.c),(i,self.v)],hit)

    def build(self):
        U,d=self.U,self.d
        pv,top,fit=self.inputs()
        sep=self.bits.separate(U,d,top)
        stored=Neighbours.encode(self,U,d,top,sep,self.contents,*vs(3004,4))
        j,i=vs(3002,2)
        lj,li=given([LT(j,self.c),LT(i,self.v)])
        a,s,t=vs(3008,3)
        goal=Bex(a,U,AND(LT(W.Z,a),self.packed(a)))
        def got(la,proof):
            table=proj(proof,0)
            tail=inst(table,self.end,fit)
            marker=use(proj(tail,1),ors(refl(self.end),W.expr[self.contents(self.end)][2]))
            positive=EditCode.positive(self,a,marker)
            addr=self.addr(j,i)
            bound=within(pv,lj,li)
            bit=inst(table,addr,lt_trans(bound,fit))
            request=self.entry(j,i)
            data=pair(refl(addr),hyp(request))
            row=put(W.expr[self.contents(addr)][2],[(j,lj),(i,li)],data)
            back=use(proj(bit,1),ors(row,EQ(addr,self.end),False))
            declared=self.bits.bit(U,a,addr)
            cell=use(proj(bit,0),hyp(declared))
            _,left0,right0=W.expr[cell.f]
            blocked=absurd(H(flip(hyp(left0)),bound),pa(15,addr),request)
            def decode(ls,lt,info):
                eq,truth=split(info)
                block,offset=split_digit(pv,j,s,i,t,li,lt,eq)
                ref=rw(flip(block),lambda z:self.entry(z,t),truth)
                return rw(flip(offset),lambda z:self.entry(j,z),ref)
            forward=cases(cell,blocked,wrap_ex(hyp(right0),[s,t],decode))
            both=pair(intro(declared,forward),intro(request,back))
            entries=intro_all([(j,self.c),(i,self.v)],both)
            return give(goal,a,la,pair(positive,entries))
        return get(stored,a,got)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3011,4)
    t=Blocks(b,Radix(b,0),*args,R)
    finish(close(args,t.inputs(),t.build()))


if __name__=='__main__':prove(*sys.argv[1:])
