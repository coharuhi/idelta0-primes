"""One-sided LK with acyclic bounded definitions and parameterized proof sharing.

The sole inputs are a primitive goal and one proof. A lemma always refers to
a checked singleton sequent. There is no table of accepted lemmas.
"""
import argparse
from functools import cache, lru_cache
import sys

import check as C
import bounded_syntax as K


def require(ok, message='bad proof or expression'):
    if not ok:
        raise ValueError(message)


def pairs(xs):
    require(len(xs)%2 == 0)
    return zip(xs[::2], xs[1::2])


def parameter(i):
    require(1 <= i <= len(K.parameters))
    return K.parameters[i-1]


# The prelude uses syntax with explicit ternary predicate parameters.
# Only the syntax constructors, capture check and unfolding in K are used.
@cache
def to_core(i):
    op, *xs = K.nodes[i]
    require(K.check_sort(i, 'term'))
    return C.make(op, *(xs if op == 'v' else map(to_core,xs)))


@cache
def from_core(i):
    if i < 0:
        return -from_core(-i)
    op, *xs = C.nodes[i]
    return K.make(op, *(xs if op == 'v' else map(from_core,xs)))


def header_axiom(index, x, y, z):
    return from_core(C.arithmetic(index, *map(to_core, (x,y,z))))


def declaration(d):
    return K.definitions[str(d)]


def define(xs, get):
    n,m,r,*args = xs
    require(n >= 0 and m >= 0 and r in (2,3) and len(args)==n+m+r+1)
    K.define(str(len(K.definitions)+1), tuple(map(get,args[:n])),
             tuple(map(parameter,args[n:n+m])), tuple(map(get,args[n+m:-1])), get(args[-1]))


def instance(f, args, get):
    n,*xs = args
    require(0 <= 2*n <= len(xs))
    terms = {get(x):get(y) for x,y in pairs(xs[:2*n])}
    graphs = {parameter(x):get(y) for x,y in pairs(xs[2*n:])}
    return K.replace(f, terms, graphs)


# The body uses closed abbreviations with a single bounded binary formula
# argument. It binds i and r only in that argument. The declaration fixes
# how many numerical arguments each abbreviation takes.
def arguments(xs):
    *ts,i,r,f = xs
    require(all(map(C.term,ts)) and C.variable(i) and C.variable(r) and i != r)
    require(C.form(f) and C.bounded[abs(f)], 'unbounded substitution')
    return ts,i,r,f


def abbreviation(d, xs):
    key = ('D',d,*xs)
    if key in C.intern:
        return C.intern[key]
    dec = declaration(d)
    ts,i,r,f = arguments(xs)
    require(not dec.predicates and len(ts)==len(dec.numbers)+len(dec.ports))
    mask = C.free[abs(f)] & ~(C.free[i] | C.free[r])
    for t in ts:
        mask |= C.free[t]
    result = C.intern[key] = len(C.nodes)
    C.nodes.append(key)
    C.free.append(mask)
    C.bounded.append(True)
    return result


@lru_cache(maxsize=262144)
def sub(f, x, t):
    if x == t or not C.free[abs(f)] & C.free[x]:
        return f
    if f < 0:
        return -sub(-f,x,t)
    if f == x:
        return t
    op,*args = C.nodes[f]
    if op == 'D':
        d,*ts,i,r,g = args
        if x not in (i,r) and C.free[abs(g)] & C.free[x]:
            require(not (C.free[t] & (C.free[i] | C.free[r])), 'predicate capture')
            g = sub(g,x,t)
        return abbreviation(d, [*(sub(a,x,t) for a in ts), i,r,g])
    a,b = args
    if op == 'E':
        require(not (C.free[a] & C.free[t]), 'quantifier capture')
        return C.make(op,a,sub(b,x,t))
    return C.make(op,sub(a,x,t),sub(b,x,t))


def abstract(f, params, names):
    """Compile a proved singleton to a formula with numbered argument places."""
    require(not K.letters[abs(f)] and all(map(K.variable,params)) and len(set(params))==len(params))
    reserved = 0

    @cache
    def visit(i, scope):
        nonlocal reserved
        if i < 0:
            return -visit(-i,scope)
        op,*xs = K.nodes[i]
        if op == 'v':
            for old,new in reversed(scope):
                if old == i:
                    return emit('v',new)
            return emit('arg',params.index(i))
        if op == 'E':
            x,g = xs
            v = K.nodes[x][1]
            y = names.get(v,v)
            require(0 <= y < 4096 and all(a==x or b!=y for a,b in scope), 'binder collision')
            reserved |= 1 << y
            return emit(op,emit('v',y),visit(g,scope+((x,y),)))
        if op == 'call':
            graph,*ports = xs
            _,key,*terms = K.nodes[graph]
            require(key not in K.parameters and not K.definitions[key].predicates)
            return emit('D',int(key),*(visit(x,scope) for x in terms+ports))
        return emit(op,*(visit(x,scope) for x in xs))

    code = []
    def emit(*row):
        code.append(row)
        return len(code)
    root = visit(f,())

    def reuse(xs):
        ts,i,r,body = arguments(xs)
        require(len(ts)==len(params))
        require(all(not (C.free[abs(x)] & reserved) for x in xs), 'capture by lemma binder')
        values = [0]
        def at(j):
            return values[j] if j>0 else -values[-j]
        for op,*args in code:
            if op == 'arg':
                value = ts[args[0]]
            elif op == 'v':
                value = C.make('v',args[0])
            elif op == 'R':
                a,b = map(at,args)
                require(not (C.free[a] & C.free[r]), 'non-simultaneous replacement')
                value = sub(sub(body,i,a),r,b)
            elif op == 'D':
                value = abbreviation(args[0],[*map(at,args[1:]),i,r,body])
            else:
                value = C.make(op,*map(at,args))
            values.append(value)
        return at(root)
    return reuse


def replay(src, goal, arithmetic, others=()):
    # Both sections use exactly the same sequent rules. Only the syntax and
    # the permitted ways to reuse earlier proofs differ.
    lemmas = [None]
    header = True
    make,free,small,nodes = K.make,K.fv,K.small,K.nodes
    variable,axiom = K.variable,header_axiom
    term = lambda x: K.check_sort(x,'term')
    form = lambda x: K.check_sort(x,'formula')
    subst = lambda f,x,t: K.replace(f,{x:t})
    expr,steps = [0],[()]
    count = ind = aliases = copies = 0
    done = False

    def get(i):
        require(0 < abs(i) < len(expr),'syntax reference')
        x = expr[abs(i)]
        require(i>0 or form(x),'negative term or function')
        return x if i>0 else -x

    def F(i):
        f = get(i)
        require(form(f),'formula expected')
        return f

    def proof(i):
        require(0 < i < len(steps),'proof reference')
        return steps[i]

    def without(i,f):
        return C.remove(proof(i),f)

    for line_no,line in enumerate(src,1):
        try:
            require(not done,'trailing data')
            op,*raw = line.split()
            a = list(map(int,raw))
            if op in ('0','1','v','+','*','=','<','R','|','E'):
                require(header or not arithmetic or op!='R', 'oracle in arithmetic')
                expr.append(make(op,*(a if op=='v' else map(get,a))))
                continue
            if header and op in ('param','fn','call'):
                if op=='param':
                    i, = a
                    j = K.fn(parameter(i))
                elif op=='fn':
                    d,*args = a
                    j = K.fn(str(d),*map(get,args))
                else:
                    j = K.call(*map(get,a))
                expr.append(j)
                continue
            if header and op=='def':
                define(a,get)
                continue
            if header and op=='lemma':
                p,n,*args = a
                require(0 <= n <= len(args))
                f, = proof(p)
                lemmas.append(abstract(f,list(map(get,args[:n])),dict(pairs(args[n:]))))
                continue
            if header and op=='body':
                require(not a)
                header = False
                make,free,small,nodes = C.make,C.free,C.bounded,C.nodes
                term,form,variable,axiom,subst = C.term,C.form,C.variable,C.arithmetic,sub
                print('Library:',count,'LK steps,',ind,'inductions,',aliases,'folds and substitutions,',
                      len(lemmas)-1,'lemmas',flush=True)
                expr,steps = [0],[()]
                count = ind = 0
                continue
            if not header and op=='D':
                d,*xs = a
                expr.append(abbreviation(d,list(map(get,xs))))
                continue
            if not header and op=='keep':
                steps = [()]+[proof(i) for i in a]
                continue
            if not header and op=='end':
                i, = a
                require(proof(i)==(goal,), 'wrong final sequent')
                for ref, target in others:
                    require(proof(ref)==(target,), f'wrong sequent at {ref}')
                done = True
                continue

            if header and op=='fold':
                p,d,i,j = a
                f,g = F(i),F(j)
                require(K.unfold(g,str(d))==f,'definition mismatch')
                seq = without(p,f)+(g,)
                aliases += 1
            elif header and op=='subst':
                p,*args = a
                f, = proof(p)
                seq = (instance(f,args,get),)
                aliases += 1
            elif not header and op=='copy':
                i,*xs = a
                require(0 < i < len(lemmas),'unknown lemma')
                seq = (lemmas[i](list(map(get,xs))),)
                copies += 1
            elif op=='id':
                i, = a
                f = F(i)
                require(nodes[abs(f)][0] in ('=','<','R','call','D'))
                seq = (f,-f)
            elif op=='pa':
                i,x,y,z = a
                seq = (axiom(i,get(x),get(y),get(z)),)
            elif op=='refl':
                i, = a
                x = get(i)
                seq = (make('=',x,x),)
            elif op=='eq':
                x,s,t,f = map(get,a)
                require(variable(x) and term(s) and term(t) and form(f))
                require(nodes[abs(f)][0] in ('=','<','R','call','D'))
                seq = (-make('=',s,t),-subst(f,x,s),subst(f,x,t))
            elif op=='ind':
                x,f = map(get,a)
                require(variable(x) and form(f) and small[abs(f)], 'unbounded induction')
                init = subst(f,x,make('0'))
                nxt = subst(f,x,make('+',x,make('1')))
                step = -make('E',x,-make('|',-f,nxt))
                seq = (make('|',-init,make('|',-step,-make('E',x,-f))),)
                ind += 1
            elif op=='w':
                p,i = a
                seq = proof(p)+(F(i),)
            elif op=='c':
                p,i = a
                f = F(i)
                seq = without(p,f)
                require(f in seq)
            elif op=='cut':
                p,q,i = a
                f = F(i)
                seq = without(p,f)+without(q,-f)
            elif op=='or':
                p,i,j = a
                f,g = F(i),F(j)
                seq = C.remove(without(p,f),g)+(make('|',f,g),)
            elif op=='and':
                p,q,i,j = a
                f,g = F(i),F(j)
                seq = without(p,f)
                require(seq==without(q,g))
                seq += (-make('|',-f,-g),)
            elif op in ('all','ex'):
                p,i,j,k = a
                x,f,t = get(i),F(j),get(k)
                require(variable(x) and term(t))
                seq = without(p,subst(f,x,t))
                if op=='ex':
                    seq += (make('E',x,f),)
                else:
                    seq += (-make('E',x,-f),)
                    require(variable(t) and all(not (free[abs(u)] & free[t]) for u in seq))
            else:
                raise ValueError('unknown instruction')
            steps.append(tuple(sorted(seq)))
            if op not in ('fold','subst','copy'):
                count += 1
        except (ValueError,TypeError,IndexError,KeyError,RecursionError) as e:
            raise ValueError(f'line {line_no}: {line[:120].strip()}: {e}') from e
    require(done,'missing end')
    print('Body:',count,'LK steps,',ind,'inductions,',copies,'lemma references')
    print('OK', len(expr)-1, 'body declarations')


class Masks(list):
    def __init__(self,xs):
        super().__init__(xs)
        self.pool = {}

    def append(self,x):
        super().append(self.pool.setdefault(x,x))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('goal')
    parser.add_argument('proof')
    parser.add_argument('--arithmetic',action='store_true')
    parser.add_argument('--also',action='append',nargs=2,metavar=('REF','GOAL'),default=[],
                        help='check another singleton in the final proof table')
    args = parser.parse_args()
    sys.setrecursionlimit(100000)
    C.free = Masks(C.free)
    target = C.read(args.goal)[0]
    others = [(int(i),C.read(path)[0]) for i,path in args.also]
    if args.arithmetic:
        require(all(node[0]!='R' for node in C.nodes[1:]),'oracle in arithmetic goal')
    with open(args.proof,encoding='ascii') as src:
        replay(src,target,args.arithmetic,others)


if __name__ == '__main__':
    try:
        main()
    except (ValueError,OSError) as exc:
        sys.exit(f'REJECT {exc}')
