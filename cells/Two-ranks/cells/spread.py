"""Alternative implementation for the sixteen-level field parameters.
Use a polynomial basis, compute one whole multiply-add as a spaced integer
product, and take powers of H and p directly. Big=2^(1024H).
The predecessor parameter now means D=(p^2)^v. Structure is the spaced
irreducible polynomial, including the leading term.
"""
from game import *
import testcell
import game

L=sq(p)
D=predecessor


def dy(x):
    return both(lt(Z,x),all0([plus(x),plus(x)],lambda a,b:
                              -eq(x,mul(plus(tw(plus(a))),b))))


def rank(i,d,base):
    # d-1=(base-1)i+(base-1)^2 k. The exponent is read below base-1.
    def verify(k):
        left=sm(d,i,tw(mul(base,k)))
        right=plus(sm(mul(base,i),mul(sq(base),k),k))
        return eq(left,right)
    return both(dy(d),ex(plus(d),verify))


def rankp(i,d):return rank(i,d,p)


def digit(c,place,base,value):
    return both(lt(value,base),ex([plus(c),plus(c)],lambda r,s:
           both(lt(s,place),eq(c,add(s,mul(place,add(value,mul(base,r))))))))


def packed(c,i,value):
    return mark('field digit',ex(Big,lambda d:both(rankp(i,d),digit(c,d,p,value))))


def powers(d):
    # d=L^j for some j
    return both(dy(d),ex(plus(d),lambda a:eq(add(d,a),plus(mul(L,a)))))


def binary(z):
    # Each L-digit is either 0 or 1.
    def piece(d):
        return imp(powers(d),ex(D,lambda a:
                   both(le(mul(d,mul(L,a)),z),lt(z,mul(d,add(mul(L,a),two))))))
    return all0(D,piece)


def even_digits(z):
    def piece(d):
        return imp(powers(d),ex(Big,lambda a:both(le(mul(d,tw(a)),z),lt(z,mul(d,plus(tw(a)))))))
    return all0(Big,piece)


def spread_relation(z,t):
    # L=2 mod L-2 and t<p<L-2.
    return ex(D,lambda a:eq(add(z,tw(a)),add(t,mul(L,a))))


def fma(a,x,c,b):
    # b = a*x + c. A,X,C,B and f are the spaced coefficients.
    # Q is the quotient in the reduction modulo the field polynomial.
    def witness(A0,X0,C0,B0,Q):
        pairs=[(A0,a),(X0,x),(C0,c),(B0,b)]
        def challenge(z):
            any0=Or(eq(z,Q),*(eq(z,f) for f,t in pairs))
            return And(imp(any0,binary(z)),
                       *(imp(eq(z,f),spread_relation(z,t)) for f,t in pairs))
        return both(all0(D,challenge),even_digits(sm(mul(A0,X0),mul(Q,structure),C0,B0)))
    return mark('field multiply-add',ex([D]*5,witness))


def fm(a,x,b):return fma(a,x,Z,b)


def horner(m,x,out,coefficient):
    def run(l):
        def step(i):
            return ex([m,p,p,p],lambda j,a,b,c:And(
                   eq(plus(add(i,j)),m),packed(l,i,a),packed(l,plus(i),b),
                   fma(x,a,c,b),coefficient(j,c)))
        return And(packed(l,Z,Z),all0(m,step),packed(l,m,out))
    return ex(Big,run)


def evaluate(word,m,x,u):
    return mark('whole polynomial',horner(m,x,u,lambda i,c:packed(word,i,c)))


def sign(x,y,u,rows,columns,coefficient,out):
    def certificate(Q):
        def col(j):
            def check(C):
                def piece(i):
                    return ex(p,lambda a:both(packed(C,i,a),coefficient(i,j,a)))
                calc=ex(p,lambda b:both(packed(Q,j,b),evaluate(C,plus(rows),y,b)))
                return both(calc,all0(plus(rows),piece))
            return ex(Big,check)
        val=ex([p,p],lambda z,g:And(evaluate(Q,columns,x,z),fm(z,u,g),parity(g,out)))
        return both(val,all0(columns,col))
    return ex(Big,certificate)


def passes(y,word,j):
    def agree(i):
        def decode(d,L0,z,a,b,c,t,r,w0):
            pos=mul(sq(K),L0)
            return And(rank(i,d,q),rank(add(J,mul(num(9),i)),L0,q),
                  digit(y,d,q,a),digit(y,mul(q,d),X,z),
                  digit(word,pos,p,b),digit(word,mul(pos,p),p,c),
                  digit(word,mul(pos,sq(p)),q,t),
                  evaluate(z,K,b,r),fma(c,r,a,w0),digit(w0,O,q,t))
        return ex([X,X,X,q,p,p,q,p,p],decode)
    return mark('scrambled digits',all0(j,agree))


def occupied(j,word,t,value):
    def source(a,b,copy):
        x=add(mul(tw(n),copy),a)
        def block(d,count,idx):
            size=mul(K,d)
            return And(rank(j,d,q),eq(mul(size,count),A),lt(idx,count),
                       digit(word,mul(sq(K),d),count,idx),
                       le(mul(size,idx),x),lt(x,mul(size,plus(idx))))
        def target(y):
            return And(eq(y,add(mul(n,copy),b)),passes(y,word,j),evaluate(y,K,t,value))
        return And(ex([X,X,X],block),ex(A,target),R(a,b))
    return mark('realized color',ex([tw(n),n,A],source))


def cell(j,word):
    def threshold(r0_,s,t,lst):
        def witness(i):
            more=both(lt(i,r0_),lt(i,s))
            def value(a):
                asc=imp(more,ex(p,lambda b:both(packed(lst,plus(i),b),lt(a,b))))
                return And(packed(lst,i,a),asc,occupied(j,word,t,a))
            return imp(both(le(i,r0_),le(i,s)),ex(p,value))
        return And(digit(word,O,K,r0_),digit(word,K,K,s),all0(K,witness))
    return mark('cell test',ex([K,K,p,X],threshold))


def certification(code,y,Q,index,w0):
    def data(x,u,d):
        omega0=add(x,mul(p,add(y,mul(p,u))))
        def parity_check(z,g,b):
            return And(evaluate(Q,coeffs,x,z),fm(z,u,g),
                       digit(code,cube(p),two,b),parity(add(g,b),d))
        return And(eq(index,add(x,mul(p,u))),ex([p,p,two],parity_check),
                   lt(w0,two),imp(eq(w0,O),prediction(code,omega0,d)))
    return mark('one-sided weight',ex([p,p,two],data))


def install_spread():
    game.install_game()
    changes=['dy','rankp','digit','packed','fm','horner','evaluate','sign','occupied',
             'passes','cell','certification']
    for lib in [words,testcell,positive,maincell,game,sweep,signs]:
        for name in changes:
            if hasattr(lib,name):setattr(lib,name,globals()[name])
    signs.cell=R


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path,help='unused, for consistency with positive.py')
    a.add_argument('output',type=Path)
    a.add_argument('--outer',action='store_true')
    args=a.parse_args()
    install_spread()
    if args.outer:
        import deduce
        args.out=args.output
        deduce.main(args)
    else:
        maincell.make_instance(args.weights,args.output)
    j,t=V(100),V(101)
    assert polarity(maincell.level_ok(j)) and polarity(sweep.value(j,t))
    print("Both matrices have a single positive occurrence of R.")
