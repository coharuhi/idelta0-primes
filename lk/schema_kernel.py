"""Finite bounded definitions and instantiation over checked open LK proofs.

All numerical variables at the outside of a judgment are parameters.
One permanent binary letter R is available throughout. Four independent
ternary letters may be instantiated by bounded graphs. A named graph can
take a list of numerical parameters and of ternary predicate parameters.
"""
from functools import cache
from typing import NamedTuple
from pathlib import Path
import open_lk

def need(ok,message):
    if not ok:raise ValueError(message)

# A formula ID carries a sign. Term and graph IDs are always positive.
nodes=[None]
keys={}
sort=[None]
small=[False]
fv=[0]
letters=[frozenset()]
definitions={}
parameters=('P1','P2','P3','P4')
def check_sort(n,s):
    return isinstance(n,int) and 0<abs(n)<len(nodes) and (n>0 or s=='formula') and sort[abs(n)]==s
def variable(n):return check_sort(n,'term') and nodes[n][0]=='v'
def new(key,ty,children,bounded=True,mask=None,symbols=None):
    if key in keys:return keys[key]
    if mask is None:
        mask=0
        for c in children:mask |= fv[abs(c)]
    if symbols is None:symbols=frozenset().union(*(letters[abs(c)] for c in children))
    n=keys[key]=len(nodes)
    nodes.append(key)
    sort.append(ty)
    small.append(bounded)
    fv.append(mask)
    letters.append(symbols)
    return n

def make(op,*xs):
    key=(op,*xs)
    if key in keys:return keys[key]
    if op=='v':
        i,=xs
        need(isinstance(i,int) and 0<=i<4096,'name')
        return new(key,'term',[],mask=1<<i)
    if op in ('0','1'):
        need(not xs,'constant')
        return new(key,'term',[])
    if op=='call':
        fn,*args=xs
        need(check_sort(fn,'graph'),'callee')
        sym=nodes[fn][1]
        arity=3 if sym in parameters else len(definitions[sym].ports)
        need(len(args)==arity and all(check_sort(t,'term') for t in args),'graph arity')
        return new(key,'formula',xs)
    a,b=xs
    if op=='|':
        need(check_sort(a,'formula') and check_sort(b,'formula'),'formula expected')
        return new(key,'formula',xs,small[abs(a)] and small[abs(b)])
    if op=='E':
        need(variable(a) and check_sort(b,'formula'),'binder')
        bounded=False
        if b<0 and nodes[-b][0]=='|' and small[-b]:
            test=-nodes[-b][1]
            bounded=(test>0 and nodes[test][:2]==('<',a) and not fv[nodes[test][2]]&fv[a])
        return new(key,'formula',xs,bounded,fv[abs(b)]&~fv[a])
    need(op in ('+','*','=','<','R') and all(check_sort(t,'term') for t in xs),'unknown operation')
    return new(key,'term' if op in ('+','*') else 'formula',xs)

def fn(sym,*xs):
    if sym in parameters:
        need(not xs,'independent graph takes no parameters')
        return new(('fn',sym),'graph',[],symbols=frozenset({sym}))
    d=definitions[sym]
    need(len(xs)==len(d.numbers)+len(d.predicates),'definition parameters')
    for t in xs[:len(d.numbers)]:need(check_sort(t,'term'),'term parameter')
    for c in xs[len(d.numbers):]:
        need(check_sort(c,'graph'),'predicate parameter')
        head=nodes[c][1]
        need(head in parameters or len(definitions[head].ports)==3,'ternary parameter expected')
    return new(('fn',sym,*xs),'graph',xs)

def V(i):return make('v',i)
def call(c,*ts):return make('call',c,*ts)
def imp(a,b):return make('|',-a,b)
def conjunction(a,b):return -make('|',-a,-b)
def mul(a,b):return make('*',a,b)
zero,one=make('0'),make('1')

class Definition(NamedTuple):
    numbers:tuple
    predicates:tuple
    ports:tuple
    body:int

def define(sym,nums,preds,ports,body):
    need(sym not in definitions and sym not in parameters,'redefinition')
    xs=tuple(nums)+tuple(ports)
    need(all(map(variable,xs)) and len(xs)==len(set(xs)),'formal parameters')
    need(set(preds)<=set(parameters) and len(preds)==len(set(preds)),'predicate parameters')
    need(check_sort(body,'formula') and small[abs(body)],'unbounded definition')
    need(not fv[abs(body)] & ~sum(fv[x] for x in xs),'unlisted number parameter')
    need(letters[abs(body)]<=set(preds),'unlisted predicate parameter')
    definitions[sym]=Definition(tuple(nums),tuple(preds),tuple(ports),body)

def replace(root,terms=None,graphs=None):
    """Simultaneous capture-free substitution. Never recurse into an image."""
    terms={} if terms is None else terms
    graphs={} if graphs is None else graphs
    for v,t in terms.items():need(variable(v) and check_sort(t,'term'),'numeric image')
    for sym,g in graphs.items():
        need(sym in parameters and check_sort(g,'graph'),'predicate image')
        head=nodes[g][1]
        need(head in parameters or len(definitions[head].ports)==3,'arity of image')
    @cache
    def rec(k,blocked):
        if k<0:return -rec(-k,blocked)
        op,*fields=nodes[k]
        if op=='v':
            return k if blocked&fv[k] else terms.get(k,k)
        if op=='fn':
            symbol,*args=fields
            if symbol in graphs:return graphs[symbol]
            return fn(symbol,*(rec(i,blocked) for i in args))
        if op=='E':
            x,f=fields
            for y,t in terms.items():
                if fv[y]&fv[k]&~blocked:need(not fv[t]&fv[x],'variable capture')
            for sym,g in graphs.items():
                if sym in letters[k]:need(not fv[g]&fv[x],'predicate capture')
            return make('E',x,rec(f,blocked|fv[x]))
        return make(op,*(rec(i,blocked) for i in fields))
    return rec(root,0)

def unfold(root,sym):
    """Expand every visible occurrence of one definition exactly once."""
    d=definitions[sym]
    @cache
    def rec(k):
        if k<0:return -rec(-k)
        op,*fields=nodes[k]
        if op=='call':
            g,*actual=fields
            _,head,*params=nodes[g]
            if head!=sym:return k
            n=len(d.numbers)
            numbers=dict(zip(d.numbers+d.ports,params[:n]+actual,strict=True))
            graphs=dict(zip(d.predicates,params[n:],strict=True))
            return replace(d.body,numbers,graphs)
        if op=='E':return make('E',fields[0],rec(fields[1]))
        if op=='|':return make('|',*map(rec,fields))
        return k
    return rec(root)

# A theorem is a derivation under an explicit finite set of hypotheses.
# The only way to import a theorem from disk is to replay a primitive stream.
class Judgment(NamedTuple):
    hyps:frozenset
    conclusion:int

def assume(f):
    need(check_sort(f,'formula'),'assumption')
    return Judgment(frozenset({f}),f)
def discharge(proof,*hs):
    f=proof.conclusion
    for h in reversed(hs):f=imp(h,f)
    return Judgment(proof.hyps.difference(hs),f)
def apply(rule,*proofs):
    hs,f=rule
    for p in proofs:
        need(f>0 and nodes[f][:2]==('|',-p.conclusion),'modus ponens mismatch')
        hs=hs|p.hyps
        f=nodes[f][2]
    return Judgment(hs,f)
def specialize(proof,terms=None,graphs=None):
    # Requiring closed hypotheses simplifies parameter and eigenvariable hygiene.
    need(not proof.hyps,'first discharge hypotheses')
    return Judgment(frozenset(),replace(proof.conclusion,terms,graphs))
def fold(proof,sym,target):
    need(check_sort(target,'formula') and unfold(target,sym)==proof.conclusion,'definition does not unfold')
    return Judgment(proof.hyps,target)
def open_forall(proof,x):
    f=proof.conclusion
    need(not proof.hyps and f<0 and nodes[-f][:2]==('E',x),'universal prefix')
    return Judgment(frozenset(),-nodes[-f][2])
@cache
def import_formula(i):
    if i<0:return -import_formula(-i)
    op,*args=open_lk.nodes[i]
    if op=='v':return V(args[0])
    if op in parameters:return call(fn(op),*map(import_formula,args))
    return make(op,*map(import_formula,args))
def load(stem):
    g=open_lk.read(stem.with_suffix('.goal'))[0]
    _,count,inductions,_=open_lk.read(stem.with_suffix('.lk'),g)
    print(stem.name,count,'primitive inferences',inductions,'bounded inductions',flush=True)
    return Judgment(frozenset(),import_formula(g))
