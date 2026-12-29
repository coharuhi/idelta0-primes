"""Short prefix counter for one parameterized family of bits.
The row term is a syntactic placeholder. The compiler replaces the entire
atom with its actual bounded formula before the primitive proof is checked.
No special-purpose substitution rule is used.
"""
from leanless.smooth.tools import *
from leanless import fastsum as fs, tower as tw, enclose as enc, interval as I
from leanless.scale import squares
import flat


slots=10


def pack_args(terms):
    v=W.Z
    for t in terms:v=add(v,t)
    return v


def unpack_args(v):
    args=[]
    for _ in range(slots):
        tag,v,t=W.expr[v]
        assert tag=='+'
        args.append(t)
    assert v==W.Z
    return args[::-1]


def statement(depth):
    Z,O=W.Z,W.O
    params=vs(600,slots)
    aux=vs(640 if slots==10 else 1250,slots)
    def weight(t,v):return I.digit(pack_args(params),t,v)
    fs.weight=weight
    for name in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        setattr(fs,name,getattr(tw,name))
    raw=fs.close(*fs.sum_proof(depth),depth)
    stats('raw')
    h,B,U,b,M=vs(1851,5)
    sealed,root=enc.closure(raw,weight,params,[h,B,U,b,*aux],depth)
    stats('sealed')
    I.O,I.Z,I.B=O,Z,B
    p=at(sealed,h,B,U,b,M,O,*aux)
    hs,_=flat.premises(p,11)
    one=hyp(hs[4])
    facts=I.bit_facts(pack_args(aux),one)
    out=apply(p,*map(hyp,hs[:5]),*facts,*map(hyp,hs[8:]))
    return close([h,B,U,b,M,*aux],hs[:5]+hs[8:],out)


def test(depth=1):
    def weight(t,v):return I.digit(pack_args(vs(600,slots)),t,v)
    I.bit=lambda x,t:R(t,x)
    tw.init(path('counter'+str(depth)),weight)
    finish(statement(depth))


if __name__=='__main__':test(int(sys.argv[1]))
