#!/usr/bin/env python3
"""A small one-sided LK checker for bounded arithmetic with a binary oracle.
Input is plain ASCII. No code from the generator is used. See FORMAT.md.
"""
import sys

def need(ok):
    if not ok:
        raise ValueError("invalid inference, syntax or reference")

# Positive numbers identify syntax nodes. Negating a formula ID negates it.
nodes = [None]
free = [0]
bounded = [False]
intern = {}

def term(a):
    return 0 < a < len(nodes) and nodes[a][0] in ('v','0','1','+','*')

def form(a):
    return 0 < abs(a) < len(nodes) and not term(abs(a))

def variable(a):
    return term(a) and nodes[a][0] == 'v'

def make(op, *xs):
    key = (op, *xs)
    if key in intern:
        return intern[key]
    mask, small = 0, True
    if op == 'v':
        i, = xs
        need(0 <= i < 4096)
        mask = 1 << i
    elif op in ('S','G'):
        need(len(xs)==10)
        *terms,i,r,F=xs
        need(all(map(term,terms)) and variable(i) and variable(r) and i!=r)
        need(form(F) and bounded[abs(F)])
        mask=free[abs(F)] & ~(free[i] | free[r])
        for t in terms:mask|=free[t]
    elif op in ('0','1'):
        need(not xs)
    else:
        a,b = xs
        mask = free[abs(a)] | free[abs(b)]
        if op == 'E':
            need(variable(a) and form(b))
            mask &= ~free[a]
            # Exists x (x<t AND P). Its dual is the bounded universal.
            body = nodes[abs(b)]
            small = b < 0 and body[0] == '|' and body[1] < 0 and bounded[abs(b)]
            if small:
                guard = nodes[-body[1]]
                small = guard[:2] == ('<',a) and not (free[guard[2]] & free[a])
        elif op == '|':
            need(form(a) and form(b))
            small = bounded[abs(a)] and bounded[abs(b)]
        else:
            need(op in ('+','*','=','<','R') and term(a) and term(b))
    intern[key] = n = len(nodes)
    nodes.append(key)
    free.append(mask)
    bounded.append(small)
    return n

from functools import lru_cache
@lru_cache(maxsize=131072)
def subst(f,x,t):
    """Replace free x by t. Reject capture instead of renaming."""
    if not (free[abs(f)] & free[x]) or x == t:
        return f
    if f < 0:
        return -subst(-f,x,t)
    if f == x:
        return t
    if nodes[f][0] in ('S','G'):
        _,*terms,i,r,g=nodes[f]
        if x not in (i,r) and free[x]&free[abs(g)]:
            need(not (free[t] & (free[i]|free[r])))
            g=subst(g,x,t)
        return make(nodes[f][0],*(subst(a,x,t) for a in terms),i,r,g)
    op,a,b = nodes[f]
    if op == 'E':
        need(not (free[a] & free[t]))
        return make(op,a,subst(b,x,t))
    return make(op,subst(a,x,t),subst(b,x,t))

def OR(p,q): return make('|',p,q)
def AND(p,q): return -OR(-p,-q)
def IF(p,q): return OR(-p,q)
def ALL(x,p): return -make('E',x,-p)
def plus(x,y): return make('+',x,y)
def mul(x,y): return make('*',x,y)
def eq(x,y): return make('=',x,y)
def lt(x,y): return make('<',x,y)

zero,one = make('0'),make('1')

def arithmetic(i,x,y,z):
    need(term(x) and term(y) and term(z))
    # Open term instances of the indicated PA-minus axioms.
    if i == 1: return eq(plus(x,zero),x)
    if i == 2: return eq(plus(plus(x,y),z),plus(x,plus(y,z)))
    if i == 3: return eq(plus(x,y),plus(y,x))
    if i == 4:
        need(variable(z) and not (free[z] & (free[x] | free[y])))
        return IF(lt(x,y),make('E',z,AND(lt(z,plus(y,one)),eq(plus(x,z),y))))
    if i == 5: return OR(eq(zero,x),lt(zero,x))
    if i == 6: return lt(zero,one)
    if i == 7: return IF(lt(zero,x),OR(eq(one,x),lt(one,x)))
    if i == 8: return IF(lt(x,y),lt(plus(x,z),plus(y,z)))
    if i == 9: return eq(mul(x,zero),zero)
    if i == 10: return eq(mul(x,one),x)
    if i == 11: return eq(mul(mul(x,y),z),mul(x,mul(y,z)))
    if i == 12: return eq(mul(x,y),mul(y,x))
    if i == 13: return IF(AND(lt(x,y),lt(zero,z)),lt(mul(x,z),mul(y,z)))
    if i == 14: return eq(mul(x,plus(y,z)),plus(mul(x,y),mul(x,z)))
    if i == 15: return -lt(x,x)
    if i == 16: return IF(AND(lt(x,y),lt(y,z)),lt(x,z))
    if i == 17: return OR(lt(x,y),OR(eq(x,y),lt(y,x)))
    raise ValueError("unknown arithmetic axiom")

def remove(seq,a):
    i = seq.index(a)
    return seq[:i]+seq[i+1:]

def read(path, goal=None):
    expr,steps = [0],[()]
    count,inductions = 0,0
    def X(i):
        need(0 < abs(i) < len(expr))
        n = expr[abs(i)]
        need(i > 0 or form(n))
        return n if i>0 else -n
    def F(i):
        n = X(i)
        need(form(n))
        return n
    def S(i):
        need(0 < i < len(steps))
        return steps[i]
    done = False
    with open(path, encoding='ascii') as stream:
        for line_num,line in enumerate(stream,1):
            try:
                op,*args = line.split()
                need(not done)
                a = list(map(int,args))
                if op in ('v','0','1','+','*','=','<','R','S','G','|','E'):
                    xs = a if op == 'v' else list(map(X,a))
                    expr.append(make(op,*xs))
                    continue
                if op == 'goal':
                    i, = a
                    need(goal is None and not free[abs(F(i))])
                    goal,done = F(i),True
                    continue
                need(goal is not None)
                if op == 'end':
                    p, = a
                    need(S(p) == (goal,))
                    done = True
                    continue
                if op == 'keep':
                    steps = [()]+[S(i) for i in a]
                    continue
                if op == 'id':
                    i, = a
                    f = F(i)
                    need(nodes[abs(f)][0] in ('=','<','R','S','G'))
                    seq = (f,-f)
                elif op in ('sum','wide'):
                    if op=='sum':import schema
                    else:import wide_schema as schema
                    h,B,U,b,N,K,i,r,body=args=tuple(map(X,a))
                    make('G' if op=='wide' else 'S',h,B,U,b,N,zero,zero,i,r,body)
                    need(term(K))
                    forbidden=sum(1<<j for j in [240,241,242,280,281,282,*range(3906,3913)])
                    need(all(not (free[abs(v)]&forbidden) for v in args))
                    seq=(schema.rule(make,subst,*args),)
                elif op == 'refl':
                    i, = a
                    seq = (eq(X(i),X(i)),)
                elif op == 'eq':
                    x,s,t,f = map(X,a)
                    need(variable(x) and term(s) and term(t))
                    need(nodes[abs(f)][0] in ('=','<','R','S','G'))
                    seq = (-eq(s,t),-subst(f,x,s),subst(f,x,t))
                elif op == 'pa':
                    i,x,y,z = a
                    seq = (arithmetic(i,X(x),X(y),X(z)),)
                elif op == 'ind':
                    x,f = map(X,a)
                    need(variable(x) and form(f) and bounded[abs(f)])
                    step = ALL(x,IF(f,subst(f,x,plus(x,one))))
                    seq = (IF(subst(f,x,zero),IF(step,ALL(x,f))),)
                    inductions += 1
                elif op == 'w':
                    p,i = a
                    seq = S(p)+(F(i),)
                elif op == 'c':
                    p,i = a
                    seq = remove(S(p),F(i))
                    need(F(i) in seq)
                elif op == 'cut':
                    p,q,i = a
                    seq = remove(S(p),F(i))+remove(S(q),-F(i))
                elif op == 'or':
                    p,i,j = a
                    seq = remove(remove(S(p),F(i)),F(j))+(OR(F(i),F(j)),)
                elif op == 'and':
                    p,q,i,j = a
                    ctx = remove(S(p),F(i))
                    need(ctx == remove(S(q),F(j)))
                    seq = ctx+(AND(F(i),F(j)),)
                elif op in ('all','ex'):
                    p,i,j,k = a
                    x,f,t = X(i),F(j),X(k)
                    need(variable(x) and term(t))
                    ctx = remove(S(p),subst(f,x,t))
                    if op == 'all':
                        g = ALL(x,f)
                        need(variable(t) and all(free[abs(v)] & free[t] == 0 for v in ctx+(g,)))
                    else:
                        g = make('E',x,f)
                    seq = ctx+(g,)
                else:
                    raise ValueError("unknown rule")
                steps.append(tuple(sorted(seq)))
                count += 1
            except (ValueError,TypeError,IndexError,RecursionError) as err:
                raise ValueError(f"{path}:{line_num}: {err}") from err
    need(done)
    return goal,count,inductions,len(expr)-1

if __name__ == '__main__':
    sys.setrecursionlimit(600000)  # Only for deeply nested substitutions.
    try:
        _,target,certificate = sys.argv
        goal,_,_,_ = read(target)
        _,n,k,m = read(certificate,goal)
        print(f"OK  {n} inferences, {k} bounded inductions, {m} syntax declarations")
    except (ValueError,OSError) as exc:
        sys.exit(f"REJECT  {exc}")
