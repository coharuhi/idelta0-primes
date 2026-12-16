"""Write a self-contained, factored LK certificate from the existing sources.

Only the writer knows what a sum is. The prelude contains the actual five
LK derivations and all logical steps connecting them. Its only sharing
operations are reuse with substitution and abbreviating a bounded formula.
"""
from functools import cache
from pathlib import Path
import argparse
import json
import sys

import open_lk as O
import schema_kernel as K


class Writer:
    def __init__(self, out):
        self.out = out
        self.n = self.q = 0
        self.defs = {}
        self.exports = {}

    def line(self, op, *args):
        print(op, *args, file=self.out)

    def proof(self, op, *args):
        self.line(op, *args)
        self.q += 1
        return self.q

    @cache
    def ref(self, i):
        if i < 0:
            return -self.ref(-i)
        head, *xs = K.nodes[i]
        if head == 'fn':
            name, *args = xs
            if name in K.parameters:
                self.line('param', int(name[1:]))
            else:
                self.line('fn', self.defs[name], *map(self.ref,args))
        else:
            self.line(head, *(xs if head == 'v' else map(self.ref,xs)))
        self.n += 1
        return self.n

    def template(self, path):
        # The old address encoding disappears here. Every line in the new
        # certificate is checked directly on the displayed predicate letters.
        nodes, steps = [0], [0]

        def number(i):
            return nodes[abs(i)] * (1 if i > 0 else -1)

        def ref(i):
            return self.ref(K.import_formula(number(i)))

        with path.open() as src:
            for line in src:
                op, *args = line.split()
                xs = list(map(int,args))
                if op in ('v','0','1','+','*','=','<','R','|','E'):
                    ts = xs if op == 'v' else list(map(number,xs))
                    nodes.append(O.decode(*ts) if op == 'R' else O.make(op,*ts))
                elif op == 'end':
                    return steps[xs[0]]
                elif op == 'keep':
                    steps = [0] + [steps[x] for x in xs]
                elif op == 'pa':
                    steps.append(self.proof(op,xs[0],*map(ref,xs[1:])))
                else:
                    k = 2 if op in ('cut','and') else int(op in ('or','c','w','ex','all'))
                    steps.append(self.proof(op,*(steps[x] for x in xs[:k]),*map(ref,xs[k:])))
        raise ValueError('missing end')

    @cache
    def identity(self, f):
        if f < 0:
            return self.identity(-f)
        head, *xs = K.nodes[f]
        if head == '|':
            a,b = xs
            i = self.proof('w',self.identity(a),self.ref(b))
            j = self.proof('w',self.identity(b),self.ref(a))
            k = self.proof('and',i,j,self.ref(-a),self.ref(-b))
            return self.proof('or',k,self.ref(a),self.ref(b))
        if head == 'E':
            x,g = xs
            i = self.proof('ex',self.identity(g),self.ref(x),self.ref(g),self.ref(x))
            return self.proof('all',i,self.ref(x),self.ref(-g),self.ref(x))
        return self.proof('id',self.ref(f))

    def apply(self, pr, other):
        p,u = pr
        q,v = other
        result = K.apply(u,v)
        g = result.conclusion
        i = self.proof('w',q,self.ref(g))
        j = self.identity(g)
        for h in sorted(v.hyps):
            j = self.proof('w',j,self.ref(-h))
        k = self.proof('and',i,j,self.ref(v.conclusion),self.ref(-g))
        out = self.proof('cut',p,k,self.ref(u.conclusion))
        for h in sorted(u.hyps & v.hyps):
            out = self.proof('c',out,self.ref(-h))
        return out,result

    def prelude(self, root):
        data, pr = {}, {}
        def at(i):
            return data[abs(i)] * (1 if i > 0 else -1)
        with (root/'rules.dag').open() as src:
            for ix,line in enumerate(src,1):
                op,*xs = json.loads(line)
                if op == 'load':
                    name, = xs
                    g = O.read(root/(name+'.goal'))[0]
                    j = K.Judgment(frozenset(),K.import_formula(g))
                    pr[ix] = self.template(root/(name+'.lk')),j
                elif op == 'v':
                    data[ix] = K.V(*xs)
                elif op in ('fn','make'):
                    name,*args = xs
                    data[ix] = (K.make if op == 'make' else K.fn)(name,*map(at,args))
                elif op == 'open':
                    i,x = xs
                    p,u = pr[i]
                    j = K.open_forall(u,at(x))
                    r = self.ref(at(x))
                    step = self.proof('ex',self.identity(j.conclusion),r,self.ref(-j.conclusion),r)
                    pr[ix] = self.proof('cut',p,step,self.ref(u.conclusion)),j
                elif op == 'assume':
                    f = at(xs[0])
                    pr[ix] = self.identity(f), K.assume(f)
                elif op == 'apply':
                    i,*args = xs
                    out = pr[i]
                    for arg in args:
                        out = self.apply(out,pr[arg])
                    pr[ix] = out
                elif op == 'discharge':
                    i,*args = xs
                    p,u = pr[i]
                    for h in reversed(list(map(at,args))):
                        if h not in u.hyps:
                            p = self.proof('w',p,self.ref(-h))
                        p = self.proof('or',p,self.ref(-h),self.ref(u.conclusion))
                        u = K.discharge(u,h)
                    pr[ix] = p,u
                elif op == 'define':
                    name,vs,ps,ports,body = xs
                    nums,ports = tuple(map(at,vs)),tuple(map(at,ports))
                    K.define(name,nums,ps,ports,at(body))
                    self.defs[name] = len(self.defs)+1
                    self.line('def',len(nums),len(ps),len(ports),*map(self.ref,nums),
                              *(int(p[1:]) for p in ps),*map(self.ref,ports),self.ref(at(body)))
                elif op == 'fold':
                    i,name,f = xs
                    p,u = pr[i]
                    j = K.fold(u,name,at(f))
                    pr[ix] = self.proof('fold',p,self.defs[name],self.ref(u.conclusion),self.ref(at(f))),j
                elif op == 'specialize':
                    i,vs,ps = xs
                    p,u = pr[i]
                    terms = {at(k):at(v) for k,v in vs}
                    preds = {k:at(v) for k,v in ps}
                    j = K.specialize(u,terms,preds)
                    args = [z for x,y in terms.items() for z in (self.ref(x),self.ref(y))]
                    args += [z for key,y in preds.items() for z in (int(key[1:]),self.ref(y))]
                    pr[ix] = self.proof('subst',p,len(terms),*args),j
                elif op == 'export':
                    key,i,name,params,pairs = xs
                    self.line('lemma',pr[i][0],len(params),*(self.ref(at(x)) for x in params),
                              *(z for pair in pairs for z in pair))
                    self.exports[key] = (self.defs[name],len(self.exports)+1)
                else:
                    raise ValueError(op)
        self.line('body')

    def body(self, src):
        # Each instruction still contributes to the same reference table.
        aliases = {}
        for op,(d,p) in self.exports.items():
            aliases[op] = 'D '+str(d)
            aliases[{'S':'sum','G':'wide'}[op]] = 'copy '+str(p)
        for line in src:
            key,space,rest = line.partition(' ')
            if key in aliases:
                line = aliases[key]+space+rest
            self.out.write(line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--templates',type=Path,default=Path(__file__).parent/'certs')
    args = parser.parse_args()
    with args.source.open(encoding='ascii') as src, args.destination.open('x',encoding='ascii') as out:
        w = Writer(out)
        w.prelude(args.templates)
        print('Prelude:',w.q,'lines of proof,',w.n,'declarations',flush=True)
        w.body(src)


if __name__ == '__main__':
    main()
