"""Short-scale univariate polynomials. The outer sum has p^2 entries.
For a short message the entire edited row fits, so concatenate its
coefficients into just one polynomial for the identifying-point argument.
The long decoder stays unchanged.
"""
from low import *
import low


def short(i,a,c,b):
    # The ith polynomial is a block of D consecutive p-digits.
    D=mul(plus(r0),sourcecols)
    return ex([X,X,X,p,p],lambda scale,base,P,z,g:And(
                 rankp(mul(i,D),scale),rankp(D,base),
                 digit(S,scale,base,P),evaluate(P,D,a,z),fm(z,c,g),parity(g,b)))


def weight(j,i,x,z,w0):
    def generate(a,c,seedarg):
        def place(i0):
            return ex(two,lambda bit0:both(short(i0,a,c,bit0),bit(seedarg,i0,bit0)))
        v0=positive.selector
        tested=ex([p,p,p,two],lambda q0,y,u,d:And(
                omega(v0,seedarg,q0,y,u),long_bit(q0,y,u,d),bit(x,v0,d)))
        use=either(positive.live,eq(w0,O))
        return And(eq(i,add(a,mul(p,c))),all0(seedbits,place),
                   every(v0,plus(H),imp(use,positive.gate(tested,j,z))))
    return both(lt(w0,two),ex([p,p,seeds],generate))


def square_table(j,t,m):
    def one(i,w):
        return ex([X,X],lambda x,z:both(shifted(j,t,x,z),weight(j,i,x,z,w)))
    return mark('square sample',cnt(sq(p),m,one))


def install(level=0,cap=16):
    low.install_low()
    sweep.unit=sq(p)
    sweep.table=square_table
    if level:
        sweep.last_parameter=34+cap
        sweep.table=lambda j,t,m:shallow(square_table(j,t,m),level,cap,True)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path)
    a.add_argument('out',type=Path)
    a.add_argument('--level',type=int,default=0)
    a.add_argument('--search',action='store_true')
    args=a.parse_args()
    install(args.level)
    j,t=V(100),V(101)
    if args.search:
        init(None)
        graph=square_table(j,t,V(105))
        print('direct',length[abs(graph)],words.rank[abs(graph)])
        for k in range(25,57):
            u=shallow(graph,k,16,True)
            print(k,length[abs(u)],words.rank[abs(u)])
    else:
        import deduce
        deduce.main(args)
        assert polarity(sweep.value(j,t))
        print("Square sample, one positive R in the induction matrix.")
