"""Thresholds for sums by an alternating challenge of short prefix tapes.
One quantified move per level, with the selected child packed in the
low bits of the next tape. The interpretation of the threshold is proved
on paper. The LK output verifies the actual conditional final inference.
"""
from positive import *
import positive
import words
import sweep
import maincell
import signs

def tape_digit(c,i,z):
    # Entry 0 is defined to be zero. The low bits of the code are
    # available to select a child of the previous tape.
    return either(both(eq(i,Z),eq(z,Z)),
                  both(lt(Z,i),ex(X,lambda d:both(rankp(mul(num(8),i),d),
                                                     digit(c,d,radix,z)))))


def many_tape_digits(requests):
    # One call to the actual tape reading predicate.
    def universal(c,i,z):
        asks=Or(*(And(eq(c,u),eq(i,j),eq(z,v0)) for u,j,v0 in requests))
        return imp(asks,tape_digit(c,i,z))
    return all0([X,plus(tapeheight),radix],universal)


def compare_tapes(prev,c,i,stop):
    # Even i > 0 wants new total > old increment.
    # Odd i wants new total < old increment, unless i is the first
    # failed inequality, in which case it must be >= the old increment.
    def read(j,x,y,z):
        requests=[(prev,j,x),(prev,plus(j),y),(c,tapeheight,z)]
        return And(digit(c,O,tapeheight,j),many_tape_digits(requests),
                   imp(parity(i,Z),lt(y,add(x,z))),
                   imp(parity(i,O),iff(lt(i,stop),lt(add(x,z),y))))
    return ex([tapeheight,radix,radix,radix],read)


def stable(c,stop):
    L=len(c)
    def clause(i,prev,cur):
        which=Or(*(And(eq(i,num(k)),eq(prev,c[k-1]),eq(cur,c[k])) for k in range(1,L)))
        return imp(both(le(i,stop),which),compare_tapes(prev,cur,i,stop))
    return all0([num(L),X,X],clause)


def leaf(c,N,weight):
    L=len(c)
    assert L%2==0
    b=tapeheight
    # The last move asks for a real weight strictly above this difference.
    def last(s,j,x,y,w0):
        def match(i,t,scale):
            pairs=[]
            p0=O
            for k in range(L-1,0,-1):
                pairs.append(And(eq(i,num(k)),eq(t,c[k]),eq(scale,mul(b,p0))))
                p0=mul(b,p0)
            return imp(Or(*pairs),ex(b,lambda d:both(digit(t,O,b,d),digit(s,scale,b,d))))
        length=O
        for _ in range(L):length=mul(length,b)
        return And(all0([num(L),X,length],match),digit(s,O,b,j),
                   many_tape_digits([(c[-1],j,x),(c[-1],plus(j),y)]),
                   lt(y,add(x,w0)),
                   imp(lt(s,N),weight(s,w0)),
                   imp(le(N,s),eq(w0,Z)))
    length=O
    for _ in range(L):length=mul(length,b)
    return ex([length,b,radix,radix,radix],last)


def lower_game(L,N,m,weight):
    assert L>0 and L%2==0
    with fresh(L) as c:
        root=ex(radix,lambda z:both(le(m,z),tape_digit(c[0],tapeheight,z)))
        def body(h0):
            return And(either(eq(h0,num(L)),parity(h0,O)),stable(c,h0),
                       imp(eq(h0,num(L)),leaf(c,N,weight)))
        f=both(root,ex(plus(num(L)),body))
        for k in range(L-1,-1,-1):f=(every if k%2 else some)(c[k],X,f)
        return mark('threshold game length '+str(L),f)


class Threshold:
    def __init__(self,path):pass
    def apply(self,X,h,B,m,N,ans,weight):
        depth={cube(p):16,sq(p):12,unit:32}[N]
        return lower_game(depth,N,ans,weight)


def flat_table(j,t,m):
    def weight(index,w):
        def try1(i,a,x,z):
            return And(eq(index,add(i,mul(cube(p),a))),
                       masked(j,t,x,a,z),request(j,i,x,z,w))
        return ex([cube(p),cube(p),X,X],try1)
    return mark('flat lower bound',cnt(unit,m,weight))


def install_game():
    positive.install()
    words.CounterTemplate=Threshold
    sweep.table=flat_table


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path,help='unused, for consistency with positive.py')
    a.add_argument('output',type=Path)
    a.add_argument('--outer',action='store_true')
    args=a.parse_args()
    install_game()
    if args.outer:
        import deduce
        args.out=args.output
        deduce.main(args)
    else:
        maincell.make_instance(args.weights,args.output)
    j,t=V(100),V(101)
    assert polarity(maincell.level_ok(j)) and polarity(sweep.value(j,t))
    print("Both matrices have a single positive occurrence of R.")
