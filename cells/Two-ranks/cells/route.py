"""One mask for each merge. The list is only (J+1) * 3v bits.
Compare the two readings for the same selected mask on either side.
Between merges flip at most one bit at each of 3v positions.
"""
import bundle
from spread import *
import spread
import positive
import game
import sweep
import words

masklist=V(34)


def shifted(j,t,x,z):
    off=tw(kbits)
    def at_position(i):
        def match(k):
            grade=both(lt(k,off),eq(i,k))
            def last(l):
                tag=ex(tagbits,lambda u:And(eq(k,add(off,u)),
                             eq(i,sm(off,Jbits,mul(l,tagbits),u))))
                return And(eq(j,plus(l)),either(grade,tag))
            def next_digit(u):
                return And(lt(j,J),eq(k,sm(off,tagbits,u)),
                           eq(i,sm(off,mul(j,ell),u)))
            def getbit(l):
                return both(either(And(lt(k,t),eq(l,j),either(grade,ex(ell,next_digit))),
                                   both(le(t,k),last(l))),
                            bit(masklist,add(mul(width,l),k),O))
            return ex(plus(J),getbit)
        toggle=ex(width,match)
        return ex([two,two,two],lambda u,y,b:And(bit(x,i,u),bit(z,i,y),parity(add(u,b),y),
                                                 iff(eq(b,O),toggle)))
    return mark('one chosen shift',all0(H,at_position))


def mask_table(j,t,m):
    def weight(i,w):
        return ex([X,X],lambda x,z:both(shifted(j,t,x,z),positive.request(j,i,x,z,w)))
    return mark('chosen-mask sample',cnt(cube(p),m,weight))


def install_route(pack=False):
    spread.install_spread()
    sweep.unit=cube(p)
    sweep.span=width
    sweep.last_parameter=34
    sweep.table=(lambda j,t,m:bundle.compact(mask_table(j,t,m))) if pack else mask_table


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path)
    a.add_argument('out',type=Path)
    a.add_argument('--pack',action='store_true')
    args=a.parse_args()
    install_route(args.pack)
    import deduce
    deduce.main(args)
    j,t=V(100),V(101)
    assert polarity(sweep.value(j,t))
    print("Selected shifts, one positive R in the induction matrix.")
