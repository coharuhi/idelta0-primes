"""Patch only the price and dyadic guards in an isolated source overlay.
The unchanged checkers never run against this private intermediate syntax.
"""
from leanless.orbit.impact import *
import dataclasses,shutil


def overlay():
    out=work/'overlays'
    out.mkdir(exist_ok=True)
    files=build.sources()
    files['price_tree.py']=Path(__file__).with_name('price_tree.py').resolve()
    for name in ('summation/rootavg','passes/fixedrate'):
        cmd=['price_tree','out']+(['constants'] if name.startswith('passes/') else [])
        lemmas[name]=build.Lemma(name,{},cmd,'')
    def rewrite(name,*replacements):
        dst=out/(name+'.py')
        dst.parent.mkdir(exist_ok=True)
        old=build.PROOF/(name+'.py')
        s=old.read_text()
        for a,b in replacements:
            if s.count(a)!=1:raise ValueError((name,a,s.count(a)))
            s=s.replace(a,b)
        dst.write_text(s)
        if files.get(dst.name)==old:files[dst.name]=dst
        for c in choices.values():
            if c.get(dst.name)==old:c[dst.name]=dst

    rewrite('alignment/aligned',
        ('LE(n, span.up(h, WIDE_DEPTH))]','LE(n, span.up(h, WIDE_DEPTH)), LE(c, span.up(h,9))]'),
        ('*map(hyp, base))','*map(hyp, base), hyp(Y.dy(n)))'))
    rewrite('alignment/indexed',("copy('aligned'), *params), 6","copy('aligned'), *params), 7"))
    rewrite('alignment/twisted',("copy('indexed'), *params), 14","copy('indexed'), *params), 15"))
    rewrite('alignment/trio',("patch(i)), *params), 15","patch(i)), *params), 16"))
    rewrite('wiring/freeforest',('open0(result, 15)','open0(result, 16)'))
    rewrite('wiring/constantframe',
       ('credit = hyp(LE(c, up(q, 7)))','both = hyp(AND(LE(c, up(q, 7)),LE(c,up(h,9))))\n    credit,paid=split(both)'),
       ('*args), 42)','*args), 43)'),('fitting, limit, number','fitting, paid, limit, number'),
       ('pj.f, credit.f','pj.f, both.f'))
    rewrite('wiring/joined',('supplies = [hyp(pre[9])','supplies = [proj(hyp(pre[9]),0)'))
    rewrite('library/readroot',
        ("""    total = tail(first0(w))
    inc = arg(allbody(total))
    truth = arg(first0(inc))
    return i, truth""","""    return i, w"""))
    rewrite('passes/valued',
        ("copy('rootavg'), *inputs), 6","copy('rootavg'), *inputs), 8"),
        ('pn = hyp(LT(Z, n))','pn = proj(hyp(guards[7]),0)'),
        ('*map(hyp, guards), pn)','*map(hyp, guards))'),
        ('intros([*guards, pn.f],','intros(guards,'))
    rewrite('passes/seedrate',
        ('open0(call, 7)','open0(call, 8)'),
        ('    entry, one, price, ends',"""    product = Y.products()
    def above(a,b):
        x,y = [D.data(proj(j,0))[1] for j in (a,b)]
        return use(at(use(at(product,x),a),y),b)
    dq=hyp(hs[5])
    dy=dq
    for _ in range(5):dy=above(dy,dy)
    dy=above(dy,dq)
    for _ in range(21):dy=above(dy,dy)
    dn=above(dy,above(dy,dy))
    assert dn.f==guards[7]
    entry, one, price, ends"""),
        ('hs[6], guards[6]], cut(bound, out)','hs[6], guards[6],hs[5]], cut(dn,cut(bound, out))'))
    rewrite('passes/pin',('open0(src, 7)','open0(src, 8)'))
    rewrite('passes/canopy',('hyp(pre[6]), proj(frame[4], 0)','hyp(pre[6]), proj(hyp(pre[9]),1),hyp(pre[5])'))
    rewrite('passes/portable',('le_le(hyp(pre[9]), limits)','le_le(proj(hyp(pre[9]),0), limits)'))
    rewrite('passes/doublepass',('supplies = [hyp(guards[9])','supplies = [proj(hyp(guards[9]),0)'))
    rewrite('passes/metered',('gs[6]]), total)','gs[6]]), proj(hyp(gs[9]),1),hyp(gs[5]))'))
    rewrite('periods/plan175',('jh, jp, price, lcode','jh, jp, pair(price,powerbound(xh,9)), lcode'))
    return files


def compile_all(stop=None):
    files=overlay()
    for name in sequence:
        if name not in changed:continue
        output=work/(name+'.lk')
        if not output.exists() and not output.with_suffix('.goal').exists():
            print('building',name,flush=True)
            lemma=lemmas[name]
            build.compile_lemma(lemma,work,files,choices)
            print('finished',name,output.stat().st_size,flush=True)
        if name==stop:break


if __name__=='__main__':compile_all(*sys.argv[1:])
