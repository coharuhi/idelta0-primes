"""Uniqueness of the lexicographically first missed edit for any reader."""
from choose_edit import picked,Decoder,dy
from short import *


def edit_args(reader,c,h,x):
    return [(c,reader.N),(h,reader.top),(x,reader.N)]


def unique_edit(reader):
    c,h,x,d,k,y=vs(8130,6)
    args=edit_args(reader,c,h,x)+edit_args(reader,d,k,y)
    lc,lh,lx,ld,lk,ly=given([LT(a,n) for a,n in args])
    p,q=given([picked(reader,c,h,x),picked(reader,d,k,y)])

    def earlier(less,prior,other,values,goal):
        valid,miss,*_=split(prior,5)
        part=split(other,5)[5-len(values)]
        (term,_),*tail=values
        payload=miss
        if tail:
            word,bound=tail.pop()
            exists=Bex(V(404),reader.N,reader.missing(values[0][0] if len(values)==3 else c,
                                                      values[-2][0],V(404)))
            payload=pair(valid,give(exists,word,bound,miss))
        smaller=put(-part.f,[(term,less),*tail],payload)
        return absurd(smaller,part,goal)

    a=[(c,lc),(h,lh),(x,lx)]
    b=[(d,ld),(k,lk),(y,ly)]
    def agree(i,other):
        u,v=a[i][0],b[i][0]
        goal=EQ(u,v)
        return tri(u,v,lambda lt:earlier(lt,p,other,a[i:],goal),lambda e:e,
                   lambda lt:earlier(lt,other,p,b[i:],goal))

    state=agree(0,q)
    fixed=rw(flip(state),lambda z:picked(reader,z,k,y),q)
    slot=agree(1,fixed)
    both=rw(flip(slot),lambda z:picked(reader,c,z,y),fixed)
    word=agree(2,both)
    return intro_all(args,intros([p.f,q.f],pack(state,slot,word)))


class RawSlots(Decoder):
    def __init__(self,N,L0):
        self.N,self.L=N,L0
        self.top=suc(L0)

    def raw(self,z,x):return R(z,x)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    N,L0=vs(8136,2)
    finish(gens([N,L0],unique_edit(RawSlots(N,L0))))


if __name__=='__main__':prove(*sys.argv[1:])
