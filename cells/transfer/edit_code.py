"""One positive candidate realizing arbitrary bits on dyadic edit slots.
The marker after the last block keeps even an all-zero candidate positive."""
from edit_places import *
from neighbours import Radix,Neighbours,iff
from long_tests import within
from triple import split_digit
from book import first_unique


class EditCode:
    def __init__(self,g):
        self.b=g.b
        self.bits=Radix(g.b,0)
        self.places=EditPlaces(g).lemma()
        self.m,self.limit,self.width,self.d,self.U=vs(2982,5)
        self.end=mul(self.width,suc(self.m))

    def request(self,h,i):return R(h,i)

    def inputs(self):
        return given([self.b.place(self.m,self.limit),LT(W.Z,self.width),
                      self.b.place(self.d,self.U),LT(self.end,self.d)])

    def addr(self,j,i):return add(mul(self.width,j),i)

    def contents(self,k):
        h,j,i=vs(2960,3)
        args=[(h,suc(self.limit)),(j,suc(self.m)),(i,self.width)]
        cell=conj(self.b.place(j,h),EQ(k,self.addr(j,i)),self.request(h,i))
        return OR(EQ(k,self.end),some(args,cell))

    def read_bit(self,h,a,i):
        j=V(2942)
        return Bex(j,suc(h),AND(self.b.place(j,h),self.bits.bit(self.U,a,self.addr(j,i))))

    def positive(self,a,marker):
        p,q=vs(2963,2)
        def got(_,data):
            pl,slot=split(data)
            def value(_,info):
                above=proj(info,0)
                odd=at(D.zgt,mul(twice(W.O),q))
                return lt_le(odd,le_le(D.factor(parts(pl,[0,0]),suc(mul(twice(W.O),q))),above))
            return get(slot,q,value)
        return get(marker,p,got)

    def realization(self):
        L0,b,d,U=self.limit,self.width,self.d,self.U
        top,pb,code,fit=self.inputs()
        sep=self.bits.separate(U,d,code)
        stored=Neighbours.encode(self,U,d,code,sep,self.contents,*vs(2965,4))
        h,i,a,j=vs(2969,4)
        lh,li,slot=given([LT(h,suc(L0)),LT(i,b),dy(h)])
        def result(a):
            hit=iff(self.read_bit(h,a,i),self.request(h,i))
            rows=Ball(h,suc(L0),IF(dy(h),Ball(i,b,hit)))
            return AND(LT(W.Z,a),rows)
        goal=Bex(a,U,result(a))
        def built(la,proof):
            table=proj(proof,0)
            tail=inst(table,self.end,fit)
            marker=use(proj(tail,1),ors(refl(self.end),W.expr[self.contents(self.end)][2]))
            positive=self.positive(a,marker)
            def locate(lj,where):
                small,pl=split(where)
                addr=self.addr(j,i)
                bound=within(pb,lj,li)
                bit=inst(table,addr,lt_trans(bound,fit))
                data=pair(pl,pair(refl(addr),hyp(self.request(h,i))))
                row=put(W.expr[self.contents(addr)][2],[(h,lh),(j,lj),(i,li)],data)
                yes=use(proj(bit,1),ors(row,EQ(addr,self.end),False))
                target=self.read_bit(h,a,i)
                back=give(target,j,lt_trans(small,next_gt(h)),pair(pl,yes))
                u,r,s,t=vs(2976,4)
                def extract(_,data):
                    other,value=split(data)
                    same=self.b.same_log(h,parts(pl,[0,0]),u,parts(other,[0,1]),j,parts(pl,[0,1]))
                    at_j=rw(same,lambda z:self.bits.bit(U,a,self.addr(z,i)),value)
                    cell=use(proj(bit,0),at_j)
                    _,left0,right0=W.expr[cell.f]
                    blocked=absurd(H(flip(hyp(left0)),bound),pa(15,addr),self.request(h,i))
                    def decode(lr,ls,lt,info):
                        power,e,truth=split(info,3)
                        exponent,offset=split_digit(pb,j,s,i,t,li,lt,e)
                        fixed=rw(flip(exponent),lambda z:self.b.place(z,r),power)
                        same_h=first_unique(r,h,fixed,pl)
                        ref=rw(same_h,lambda z:self.request(z,t),truth)
                        return rw(flip(offset),lambda z:self.request(h,z),ref)
                    return cases(cell,blocked,wrap_ex(hyp(right0),[r,s,t],decode))
                forward=get(hyp(target),u,extract)
                return pair(intro(target,forward),intro(self.request(h,i),back))
            located=law(self.places,self.m,L0,h,top,D.from_succ(h,L0,lh),slot)
            entry=get(located,j,locate)
            all_bits=intro_all([(h,suc(L0))],intro(slot.f,intro_all([(i,b)],entry)))
            return give(goal,a,la,pair(positive,all_bits))
        return get(stored,a,built)

    def theorem(self):
        return close([self.m,self.limit,self.width,self.d,self.U],self.inputs(),self.realization())


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(EditCode(Growth(b)).theorem())


if __name__=='__main__':prove(*sys.argv[1:])
