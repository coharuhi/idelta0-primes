"""Build the extraction report with python3 scripts/build-extraction.py.

Uses ReportLab 4.4 and Matplotlib 3.10, including its bundled DejaVu fonts.
Report data are for the fixed source revision below. See page 10 for commands.
"""
from functools import cache
from datetime import datetime, timezone
from pathlib import Path
import math
import os
import re
import matplotlib as mpl
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT = Path(__file__).resolve().parents[1]
GIT = 'https://github.com/coharuhi/idelta0-primes'
REV = 'da6f04c0806a7980984a7d9e0699695e5c0e778e'
BASE = GIT + '/blob/' + REV + '/'
NOW = GIT + '/blob/main/'
INK, TEXT, DIM = '#142B43', '#203448', '#455F72'
TEAL, SEA, MINT = '#006B66', '#147A78', '#EAF6F3'
RUST, SAND, ICE, LINE = '#9F4728', '#FCF1E8', '#F0F4F8', '#CBD8DE'
WHITE = '#FFFFFF'
W, H = A4
M = 48
C = W - 2*M
page_no = 0
y = 0
os.environ['SOURCE_DATE_EPOCH'] = str(int(datetime(2026, 12, 17, tzinfo=timezone.utc).timestamp()))
canvas = Canvas(str(ROOT / 'proof-extraction.pdf'), pagesize=A4,
                invariant=1, pageCompression=1)
canvas.setAuthor('coharuhi')
canvas.setCreator('coharuhi')
canvas.setTitle('Extracting the LK proofs of weak pigeonhole and unbounded primes')
canvas.setSubject('Proof data, summation, verification and induction complexity')
mpl.rcParams['mathtext.fontset'] = 'dejavuserif'
mathtext = MathTextParser('path')
for key, name in [('S', 'Sans'), ('B', 'Sans-Bold'), ('R', 'Serif'),
                  ('H', 'Serif-Bold'), ('M', 'SansMono')]:
    path = Path(mpl.get_data_path()) / 'fonts' / 'ttf' / f'DejaVu{name}.ttf'
    pdfmetrics.registerFont(TTFont(key, str(path)))


@cache
def mathfont(path):
    key = 'math-' + Path(path).stem
    pdfmetrics.registerFont(TTFont(key, path))
    return key


@cache
def formula(src, size):
    return mathtext.parse('$'+src+'$', dpi=72, prop=FontProperties(size=size))


def rect(x, t, w, h, color):
    canvas.setFillColor(HexColor(color))
    canvas.rect(x, H-t-h, w, h, fill=1, stroke=0)


def line(x, t, xx, tt, color=LINE, weight=0.65):
    canvas.setStrokeColor(HexColor(color))
    canvas.setLineWidth(weight)
    canvas.line(x, H-t, xx, H-tt)


def text(x, t, string, face='S', size=10, color=TEXT, align='left', limit=None, url=None):
    width = pdfmetrics.stringWidth(string, face, size)
    if limit is not None and width > limit + 0.1:
        raise ValueError((page_no, string, round(width, 2), round(limit, 2)))
    x -= {'left': 0, 'right': width, 'center': width/2}[align]
    canvas.setFillColor(HexColor(color))
    canvas.setFont(face, size)
    canvas.drawString(x, H-t, string)
    if url:
        canvas.linkURL(url, (x, H-t-2, x+width, H-t+size), relative=0)
    return width


def mathdraw(x, t, src, size, color, center=False):
    a = formula(src, size)
    if center:
        x -= a.width/2
    for f, z, code, u, v in a.glyphs:
        face = mathfont(f.fname)
        if code not in pdfmetrics.getFont(face).face.charWidths:
            raise ValueError((src, f.fname, code))
        text(x+u, t-v, chr(code), face, z, color)
    for u, v, w, h in a.rects:
        rect(x+u, t-v-h, w, h, color)


def paragraph(src, size=10.4, leading=15.45, gap=8, face='R', color=TEXT,
              x=M, width=C, start=None):
    """Wrap words, keeping inline TeX and adjacent punctuation together."""
    global y
    at = y if start is None else start
    space = pdfmetrics.stringWidth(' ', face, size)
    contents = re.findall(r'(?:\$[^$]+\$|[^$\s])+', src)
    pos = x
    for word in contents:
        bits = []
        for i, part in enumerate(word.split('$')):
            if not part:
                continue
            if i % 2:
                bits.append((None, part, formula(part, size+.25).width))
            else:
                bits.append((face, part, pdfmetrics.stringWidth(part, face, size)))
        length = sum(b[2] for b in bits)
        assert length <= width, (page_no, word)
        if pos + length > x + width + 0.01:
            pos = x
            at += leading
        for font, part, w in bits:
            if color is None:
                pass
            elif font:
                text(pos, at + size, part, font, size, color)
            else:
                mathdraw(pos, at + size, part, size+.25, color)
            pos += w
        pos += space
    at += leading + gap
    if start is None:
        y = at
    return at


def head(s):
    global y
    y += 16
    text(M, y, s, 'B', 12.2, TEAL, limit=C)
    y += 8


def equation(s, size=12, height=30):
    global y
    if formula(s, size).width > C-8:
        raise ValueError((page_no, s, formula(s, size).width))
    mathdraw(W/2, y + height*.54, s, size, INK, center=True)
    y += height


def note(title, s, warm=False):
    global y
    top = y+3
    accent = RUST if warm else TEAL
    # Measure the wrapped text, then paint the panel and its text.
    params = dict(size=9.9, leading=14.75, face='S', width=C-29,
                  x=M+14, start=top+27, gap=10)
    bottom = paragraph(s, **params, color=None)
    rect(M, top, C, bottom-top, SAND if warm else MINT)
    rect(M, top, 2.8, bottom-top, accent)
    text(M+14, top+18, title, 'B', 10.3, accent, limit=C-25)
    paragraph(s, **params)
    y = bottom+10


def table(widths, rows, fs=9.2, h=22, left=1, header=8.5):
    global y
    assert abs(sum(widths) - 499) < 0.01, sum(widths)
    y += 3
    for n, row in enumerate(rows):
        assert len(row) == len(widths)
        rect(M, y, C, h, INK if n == 0 else (ICE if n % 2 else WHITE))
        x = M
        for j, (s, width) in enumerate(zip(row, widths)):
            align = 'left' if j < left else 'right'
            face = 'B' if n == 0 else 'S'
            size = header if n == 0 else fs
            color = WHITE if n == 0 else (INK if j < left else TEXT)
            text(x+7 if j < left else x+width-7, y+h/2+size*.35,
                 s, face, size, color, align, width-13)
            x += width
        y += h
    line(M, y, W-M, y)
    y += 10


def small(s):
    paragraph(s, size=9.05, leading=13.45, face='S', color=DIM)


def code(*rows):
    global y
    rect(M, y, C, 15+len(rows)*13.4, ICE)
    for i, row in enumerate(rows):
        text(M+10, y+15+i*13.4, row, 'M', 8.6, INK, limit=C-17)
    y += 25+len(rows)*13.4


def page(section, title, deck):
    global page_no, y
    if page_no:
        finish()
    page_no += 1
    canvas.bookmarkPage('p'+str(page_no))
    canvas.addOutlineEntry(title, 'p'+str(page_no))
    text(M, 34, 'LK    /    PROOF EXTRACTION', 'B', 8.3, TEAL)
    text(W-M, 34, section.upper(), 'B', 8.3, DIM, 'right')
    line(M, 45, W-M, 45)
    text(M, 85, title, 'H', 23.8, INK, limit=C)
    y = 100
    paragraph(deck, size=11.15, leading=16.95, face='S', color=DIM, gap=11)


def finish():
    if y > 784:
        raise ValueError(f'Page {page_no} runs into the footer')
    print('page', page_no, 'body ends', round(y, 1))
    line(M, 794, W-M, 794)
    text(M, 811, 'coharuhi    /    17 December 2026', 'S', 8.4, DIM, url=GIT)
    text(W-M, 811, f'{page_no:02d}   /   10', 'B', 8.5, TEAL, 'right')
    canvas.showPage()


page('01    /    Research report', 'Extracting the LK proofs',
     r'How much of the weak pigeonhole principle and the infinitude of primes can we check directly in bounded arithmetic?')

note('Current result',
     r'Both proofs pass compressed replay. A program specifies their primitive LK inferences, including the summation arguments. The complete primitive streams are too large for line-by-line replay. Two short summation instances from the arithmetic proof have passed that stronger test.')
head('The two target sentences')
paragraph(r'Write $[n]=\{0,\ldots,n-1\}$. For $n>0$, suppose a binary relation $\alpha$ relates each input in $[2n]$ to some output in $[n]$. Then two distinct inputs share an output. This is the doubling form of the weak pigeonhole principle (WPHP). The proof in $I\Delta_0(\alpha)$ allows the predicate in bounded induction. It assumes neither uniqueness of outputs nor a numerical code for the relation.')
paragraph(r'The second proof uses arithmetic alone. In $I\Delta_0$ it proves that every number has a larger prime and that, for $a\geq 6$, there is a prime $p$ with $a<p\leq a^{11}$. Its proof of the required pigeonhole instance is included. The two files cover these fixed targets. The more general quantitative schema belongs to the companion paper.')
head('What the extraction adds')
paragraph(r'Neither stored file is a pure LK proof. Each uses two graph abbreviations and two derived rules for their conditional theorems. Eliminating these requires no new arithmetic axiom. The program specifies which earlier sequents to use, which formulas to substitute and how to derive identities on the resulting compound formulas. One can ask for an individual inference deep inside a wide sum.')
paragraph(r'For example, the default arithmetic file has 26,196,270 proof steps. The numbered expansion has about $1.19\times10^{34}$. With a tighter estimate and more sharing, the present construction lies between $1.16\times10^{17}$ and $1.39\times10^{18}$ steps. These sizes describe particular derivations. The minimum proof length is unknown.')
head('How much induction?')
paragraph(r'For the hierarchy $T_1^i(\alpha)$, a direct block count gives a very large constant. Changing the summation graph gives a paper argument that level 350 suffices under Buss’s closure convention. Level one is excluded for the relation theorem. These arguments leave the least sufficient level undetermined.')
paragraph('Throughout, proof refers to the LK derivation. The Lean metaproof establishes provability of the summation schemas separately. We have no formal verification of the full extraction algorithm in Lean or in arithmetic.')
small('Pages 2–4 trace the argument and its checks. Pages 5–6 give exact counts and bounds. Pages 7–9 explain the hierarchy estimates. Page 10 gives reproduction commands and sources.')


def diagram():
    """Arrows run from a prerequisite to one of its uses."""
    global y
    top = y+3

    def box(x, t, w, label, gloss, kind=0):
        a, b = [(ICE, INK), (MINT, TEAL), (SAND, RUST), (INK, WHITE)][kind]
        x, t = M+x, top+t
        rect(x, t, w, 46, a)
        rect(x, t, 2.2, 46, b if kind != 3 else SEA)
        text(x+w/2, t+18.7, label, 'B', 9.35, b, 'center', w-10)
        text(x+w/2, t+33.2, gloss, 'S', 8.15, b if kind == 3 else TEXT, 'center', w-9)

    def arrow(*coords, color=SEA):
        for (x1, t1), (x2, t2) in zip(coords, coords[1:]):
            line(M+x1, top+t1, M+x2, top+t2, color, 1.15)
        a, b = coords[-2]
        x, t = coords[-1]
        theta = math.atan2(t-b, x-a)
        for diff in (-.48, .48):
            line(M+x, top+t, M+x-5.3*math.cos(theta+diff),
                 top+t-5.3*math.sin(theta+diff), color, 1.15)

    box(0, 0, 155, 'Prefix sums', 'Coded intervals  ·  p. 3', 1)
    box(172, 0, 155, 'Designs and decoding', 'Recover a message  ·  §§3, 5')
    box(344, 0, 155, 'Missed update', 'One change fails  ·  §4')
    arrow((77, 46), (77, 68))
    arrow((249, 46), (249, 68))
    arrow((421, 46), (421, 68))
    box(0, 68, 499, 'Two passes give uniform averaging trees',
        'A failed estimate would let the fixed decoder realize the missing change  ·  §§2–6', 1)
    arrow((128, 114), (128, 136))
    arrow((376, 114), (376, 136))
    box(0, 136, 239, 'Mixing by a short walk', 'Four shears and four flips  ·  §7')
    box(260, 136, 239, 'Projection of preimages', 'Discard one block and walk  ·  §8.1')
    arrow((239, 159), (260, 159))
    arrow((118, 182), (118, 204))
    arrow((378, 182), (378, 204))
    box(0, 204, 499, 'Density inequality and induction on target intervals',
        'Control every projection, then take the identity at the root  ·  §§8.2–9', 1)
    arrow((118, 250), (118, 272))
    box(0, 272, 239, 'Relativized WPHP', 'A total relation from 2n to n collides', 3)
    box(260, 272, 239, 'Compression from a prime gap', '9ae inputs into 8ae slots  ·  §1.2', 2)
    arrow((118, 318), (118, 340))
    arrow((378, 318), (378, 340), color=RUST)
    box(0, 340, 499, 'Eight coordinates and arithmetic substitution',
        'Apply doubling to the product relation, then cut with the prime-gap implication', 2)
    arrow((249, 386), (249, 408), color=RUST)
    box(0, 408, 499, 'Prime in the stated interval and hence unbounded primes',
        'The final derivation contains arithmetic formulas throughout', 3)
    y = top+467


page('02    /    Dependencies', 'How the main lemmas fit together',
     'Arrows point from a lemma to a use of it. Section numbers refer to the companion paper. The diagram groups intermediate cuts by their mathematical role.')
diagram()
paragraph(r'The averages estimate densities without listing every input. If there is no collision, choosing the least related output gives an injection. The interval induction bounds the density of each projected preimage. At the root, all inputs must fit the resulting bound, which rules out doubling.')
paragraph(r'For the arithmetic branch put $e=\lfloor\log_2 a\rfloor$. A prime gap would route bit positions of the rows $a^{10}+j$, $j<a$, into too few slots. Three product squarings suffice because $9^8>2\cdot8^8$. Restrict the product domain to twice the target size and apply WPHP. Taking $a=k+6$ gives a prime above $k$.')


page('03    /    The summation lemmas', 'What a summation call proves',
     r'Each instruction supplies one instance of a conditional theorem. The schema varies with the bounded weight formula $F(i,r)$, which can itself contain earlier sums.')
head('Inputs and coding conditions')
paragraph(r'Let $D(m)$ mean that $m>0$ and every divisor of $m$ greater than one is even. This is the dyadic test. A place of rank $j$ is a number $z$ satisfying')
equation(r'D(z)\ \wedge\ \exists w\leq z\ (z+w=1+Bw\ \wedge\ \exists l\leq z\ (w=bl+j)).',11.35)
paragraph(r'Take $0<h<b$, $B=b+1$, $1<B$ and $D(B)$. Require a place of rank $h$ at most $U$. For every $i$ there must be exactly one $r<B$ satisfying $F(i,r)$, and each such $r$ must be at most $K$. Write $w(i)$ for that value. Finally require')
equation(r'p_0=h,\qquad p_{j+1}=p_jp_j,\qquad N\leq p_d,\qquad p_dK<B.')
paragraph(r'The last two inequalities bound the requested length and prevent overflow. The graph itself omits $K$, so the same formula works with different proved caps. All of these hypotheses must be supplied when using the implication.')
head('Conclusion')
paragraph(r'The defined graph $Q_d(t,v)$ gives exactly one value $v<B$ at each time $t$. This value is at most $NK$. Write it as $P(t)$. The theorem supplies')
equation(r'P(0)=0,\qquad P(t+1)=P(t)+w(t)\quad(t<N).')
paragraph(r'The formula instructions S and G denote the short and wide graphs. The proof instructions “sum” and “wide” supply their theorems. The depths are 17 and 42 in the default build. The shorter build uses 39 for the wide graph.')
head('Why the construction works')
paragraph(r'For an interval $[s,s+L)$ maintain the total of weights at indices below the cutoff $t$. Assuming $A<B$, the invariant gives existence, uniqueness, a cap $A$, zero at time zero and the change when the cutoff moves one step. At length one, the value is $w(s)$ if $s<t$ and zero otherwise.')
paragraph(r'Combine $h$ adjacent intervals. One code $c<BU$ stores the $h+1$ successive partial totals as base-$B$ digits. The rank witness provides the places. Bounded induction appends one digit at a time. Comparing two tapes shows that only the child containing the new index can change. Thus length and cap become $hL$ and $hA$.')
paragraph(r'Compose two transitions, apply the result to the length-one seed, normalize the products and clip at $N$. The clipped value is zero for $t>N$. Each squaring doubles the number of growth steps. At fixed depth $d$ this is a finite construction with $2^d$ steps.')


page('04    /    Verification', 'What has actually been checked',
     'The LK proof and the Lean metaproof supply independent evidence. The LK extraction path works without invoking Lean or a completeness theorem.')
head('The primitive calculus')
paragraph(r'One-sided LK has equality, 17 arithmetic axiom forms and induction on bounded formulas with parameters. Cuts and references to earlier proofs are allowed. Primitive identity and equality substitution require literals. The primes checker rejects oracle declarations.')
paragraph('Substituting a bounded formula preserves bounded induction. Rename bound variables first to prevent capture. For compound identities and equality substitutions, work up from literals through each connective and quantifier.')
head('Three ways to inspect the sums')
paragraph(r'1.  The default replay checks five open LK proofs for the seed, growth, composition, normalization and clipping, then their composition and instantiation. The factored format includes those proofs and uses general operations on bounded definitions.')
paragraph(r'2.  Two alternating growth blocks provide 147 output registers each. The verifier checks their primitive instructions with formal inputs, all requested outputs, the joins at each width and the conclusions. A linker instantiates the result at each weight and six numerical arguments.')
paragraph(r'3.  A separate checker has replayed two streams of primitive instructions at depth 17, with the original arithmetic weight, length and cap up to renaming and closure of parameters. The main proof supplies the premises of these conditional theorems.')
table([189, 130, 91, 89], [
    ['Literal replay', 'Inferences', 'Inductions', 'Time¹'],
    ['Arithmetic call 1', '1,738,314,709', '524,294', '46 min'],
    ['Arithmetic call 168', '1,738,310,852', '524,294', '49 min']])
small('¹ Approximate times on one Linux setup, with 1,684 MiB peak checker memory in each run. These standalone proofs prune unused outputs and have their own numbering.')
head('The remaining trust')
paragraph(r'Compressed verification relies on correct handling of formal registers, repetition, bounded substitution and the linker. The Lean metaproof proves provability of the original schemas by reasoning in arbitrary models and applying completeness. It does not certify the writer, verifier, index, proof files or the estimates in this report.')
note('Why this is different from assuming WPHP',
     'The prefix-sum proof uses only coding and arithmetic. Even when the weight mentions the oracle, no pigeonhole principle enters its derivation. The decoder, averaging and projection arguments still have to prove WPHP. The remaining risk is an error in the expansion or its verification.', True)


# Static measurements. Each row represents one complete proof file.
# Body values come from profile.py and the stream sizes. Numbered lengths
# come from measure.py, shared bounds from upper.cpp. Cross-check below.
# target, wide depth, steps, cuts, ind, syntax, bytes,
# numbered length, shared upper bound, numbered ind, shared ind, cuts in both
DATA = [
    ('WPHP', 42, 25532571, 2831343, 2681, 9358542, 822011995,
     11932899902657133385455201622961216, 11062799629543518448,
     562951571919763, 281476044700311, 194359030214750324, 97179604439656400),
    ('Primes', 42, 26196270, 2974010, 2733, 9526763, 843117589,
     11936310379226156771920747784656331, 11062799631622286675,
     562951571919815, 281476044700363, 194359030214892991, 97179604439799067),
    ('WPHP', 39, 25534721, 2832478, 2681, 9359440, 822094070,
     11523983112899512820118045422007462, 1382855389254760790,
     70370362676115, 35185440078487, 24295367723381987, 12147773193972799),
    ('Primes', 39, 26198420, 2975145, 2733, 9527661, 843201521,
     11527393589468536206583591583702577, 1382855391333529017,
     70370362676167, 35185440078539, 24295367723524654, 12147773194115466),
]


def number(x):
    return f'{x:,}'


def label(row):
    return f'{row[0]} · {row[1]}'


def data_table(widths, headers, columns, **style):
    table(widths, [headers]+[[label(v), *(number(v[k]) for k in columns)]
                             for v in DATA], **style)


for v in DATA:
    for j, (short, wide) in enumerate([(3087, 32), (2037, 16)]):
        total = short + wide
        layers = (short << 17) + (wide << v[1])
        assert v[9+j] == v[4] + 4*layers + 6*total
        assert v[11+j] == v[3] + 3119 + 1381*layers + 4490*total

page('05    /    Measurements', 'How long are the proofs?',
     'The number after each target is the wide depth. Depth 42 is the default. Depth 39 uses a tighter estimate for the same goals. Short sums always use depth 17.')
head('A.  Replayed bodies with the two derived rules')
data_table([87, 86, 83, 74, 81, 88],
           ['File', 'Inferences', 'Cuts', 'Inductions', 'Syntax', 'Bytes'],
           [2, 3, 4, 5, 6], fs=8.85, h=19.5, header=8.1)
small('Each file counts 3,087 short and 32 wide calls once each. Syntax counts term and formula declarations. Replay also needs 1,409,349 program bytes and the goal. The primes proof includes its WPHP instance.')
head('B.  Primitive inference counts calculated after expansion')
data_table([78, 273, 148],
           ['File', 'Numbered order  ·  exact', 'Extra sharing  ·  upper bound'],
           [7, 8], fs=9.0, h=19.5, header=8.0)
small('Both orders preserve cuts and earlier proof references. The numbered order inserts the general proof anew at each call. Extra sharing retains 2,037 short and 16 wide general proofs, and shares matching subproofs. Neither column records a completed literal run.')
head('C.  Exact counts within those primitive orders')
data_table([62, 100, 100, 119, 118],
           ['File', 'Ind. numbered', 'Ind. shared', 'Cuts numbered', 'Cuts shared'],
           [9, 10, 11, 12], fs=8.0, h=19.5, header=7.95)
small('Each induction axiom instance and each cut is already an inference. These are counts of occurrences, with reuses by reference counted once. Declarations, register bookkeeping, renumbering and the final selection of the theorem contribute zero inferences.')
note('A useful comparison',
     'With WPHP left as a premise, the arithmetic reduction alone takes 616,284 primitive inferences, including 48 inductions and 137,964 cuts.')


page('06    /    Counting method', 'Counting without printing',
     r'The composition tree has $n=2^d$ growth steps and $n-1$ joins. Add the block counts first, then account for the formulas that replace the weight predicate.')
head('One generic derivation')
table([198, 102, 101, 98], [
    ['Block', 'Inferences', 'Inductions', 'Cuts'],
    ['Common prefix including seed', '28,269', '5', '4,302'],
    ['Growth, either parity', '11,940', '4', '1,319'],
    ['Join of two implications', '1,322', '0', '62'],
    ['Final block', '2,001', '1', '250']], h=19.5)
paragraph(r'The three totals below exclude one additional linking cut per call.')
equation(r'13\,262n+28\,948,\qquad 4n+6,\qquad 1\,381n+4\,490.')
head('What changes when the weight is a formula?')
paragraph(r'Identity or equality transport costs one inference per literal, two per quantifier and five per binary connective. Complement exchanges the sides. Write $C(F)$ for this cost, counting occurrences. Each layer contains the old graph once. The seed and clipping add 50. Each layer adds 830, giving')
equation(r'C(Q_d[F])=C(F)+50+830\cdot 2^d.')
paragraph(r'In each general proof, 45 predicate leaves become derivations costing $C(F)$ each. Match the conclusion to the requested bound names, introduce six numerical arguments and cut. The numbered count also expands 149,879 compound identities and equality transports in each body. These logical operations add no inductions. Large nested weights explain why even short calls can dominate the total.')
head('Where the savings come from')
paragraph(r'Share a general proof across argument values, reuse identities of exactly equal inner formulas, then reuse four digit tests across alternating layers. In those inner layers this reduces the extra cost from 830 to $830-4\cdot183=98$. The shared length bound charges conservatively for transports. Its cut and induction counts depend only on how many general proofs are retained.')
paragraph(r'Depth 39 uses a tighter bound on the number of seeds. For $r=q^{32}$, $N=rq$ and $1\leq q\leq h^{2^{11}}$, first group the factors in threes. Since $q^3\leq r$,')
equation(r'N^3\leq r^4=q^{128},\qquad (N^{2^{20}})^6=(N^3)^{2^{21}}\leq q^{2^{28}}\leq h^{2^{39}}.',11.4)
small('This costs 2,150 extra body inferences and cuts the wide layer count by eight. Even after sharing, the 16 wide proofs alone retain 116,653,785,660,984,944 steps after subtracting their 45 replaced leaves per copy.')


page('07    /    Induction complexity', 'Which hierarchy level suffices?',
     r'In $T_1^i(\alpha)$, the subscript selects the language with binary length and without smash. The superscript restricts ordinary successor induction to $\Sigma_i^b(\alpha)$ formulas. For instance, $\exists x\ \exists y\ \forall z$ with ordinary bounds has two blocks. [1]')
paragraph(r'Use a binary predicate, or a unary oracle on the code $(x+y)^2+x$. Primes need no oracle. Only the matrices $F(x)$ on induction lines are restricted. Cuts and general quantifier rules are unrestricted. The 17 arithmetic leaves follow by elementary induction, including bounded difference for $x<y$.')
head('Syntactic audit of the actual files')
table([153, 113, 117, 116], [
    ['Matrices in either file', 'Max. rank', 'Σ bound', 'Π bound'],
    ['Body, S and G atomic', '269', '85', '84'],
    ['42  /  expanded body', '52,776,565,998,561', '26,388,282,999,115', '26,388,282,999,114'],
    ['42  /  inside the sums', '52,776,565,998,507', '26,388,282,999,115', '26,388,282,999,115'],
    ['39  /  expanded body', '6,597,077,631,969', '3,298,538,815,819', '3,298,538,815,818'],
    ['39  /  inside the sums', '6,597,077,631,915', '3,298,538,815,819', '3,298,538,815,819']],
    fs=8.65, h=20.8)
small('Both files give the same maxima, with or without extra sharing. Rank counts nested quantifiers on a longest path. The other columns bound alternating blocks.')
paragraph(r'Level 85 describes only the surface syntax. In the original language the expanded rows give sufficient levels 26,388,282,999,115 at depth 42 and 3,298,538,815,819 at depth 39. These are constants independent of the input.')
head('How the counter handles a chain of trillions of formulas')
paragraph(r'Assign a pair $(s,p)$ of sufficient existential-first and universal-first levels. Atoms get $(0,0)$. Negation swaps the pair. A binary Boolean combination in negation normal form takes componentwise maxima. An existential gives $(k,k+1)$ for $k=\max(1,s)$. Use duality for a universal. Rename variables and merge like blocks, padding by dummy quantifiers. Write $x<t$ with bound $x\leq t$ and an internal guard so the quantifier range used for prenexing is nonempty.')
paragraph(r'In a growth layer the path to the old graph has this bounded prefix. The last universal comes from a negated existential that names the start of the child interval.')
equation(r'\exists c\ \forall j\ \exists x\ \exists y\ \forall u\ \forall a\ \neg P(a,t,u).')
paragraph(r'For input rank $q$ the new rank is $\max(q+6,9)$. The new pair is $(k,k+1)$ with $k=\max(s+3,6)$, including digit tests. Each subsequent layer adds six to rank and three to each level. The final clip adds one existential. The counter also reads every induction in the common and final blocks and the last use of each growth parity. Monotonicity covers earlier layers. Joins introduce no inductions.')


page('08    /    A different definition', 'Why level 350 can suffice',
     r'This is a mathematical translation of the proof under Buss’s convention [1]. It changes the bounded formula for a sum. The stored LK files use the definition measured on page 7.')
head('Use the value that exists')
paragraph(r'Let $P$ denote the input interval graph and $x,y$ consecutive digits of the tape. A row of the original graph tests that every $u<B$ satisfying $P(s+jL,t,u)$ gives $y=x+u$. Instead ask for a witness. Keep the tape, endpoints and digit tests, using this row condition for the child value')
equation(r'\exists u<B\ \left(P(s+jL,t,u)\ \wedge\ y=x+u\right).')
paragraph(r'The input invariant gives exactly one such child value before testing the equation. Indeed $hA<B$ and $h>0$ imply $A<B$. Under these hypotheses the two tests are equivalent. Instantiate the growth proof with the modified child and convert its output using this equivalence. Iterate externally. The output invariant is conditional on the cap, so equivalence outside the hypotheses is unnecessary.')
head('Bound the row index sharply')
paragraph(r'Use $\forall j\leq |U|$ with guard $j<h$. A quantifier bounded by the binary length of a term is sharply bounded. Buss’s classes allow such a universal between existential blocks without charging another alternation. Here is why the coding assumptions imply $h\leq |U|$.')
paragraph(r'First, if $z\leq r$ are dyadic then $z$ divides $r$. For $z>1$ halve both numbers. Dyadicity and order persist, so bounded induction on an upper bound for $r$ proves divisibility. For different ranks $i<j\leq h$ equality is impossible by uniqueness of the remainder modulo $b$. For witnesses $z\leq r$ of these ranks write $r=az$. Both are $1$ modulo $b$, so $a>1$ is also $1$ modulo $b$. Hence $Bz\leq r$.')
paragraph(r'Induct on $i\leq h$ to get a rank-$i$ witness $z\leq U$ with $i\leq |z|$ no larger than any witness of ranks $i$ through $h$ up to $U$. Start at 1. Multiply by $B$ for the next rank. In $z=1+bw$ the coefficient becomes $z+w$, with the next remainder. The comparison just proved bounds $Bz$ by every later witness, including the supplied rank-$h$ witness. Also $Bz\geq2z$ increases length by at least one.')
paragraph(r'Doubling preserves dyadicity since any odd divisor of twice a number divides the number. Halving one dyadic factor and using this observation proves product closure by bounded induction. These auxiliary inductions have small bounded matrices. The rank test has depth three, and the witness induction adds one existential and two comparisons.')
note('The gain',
     r'The child now occurs positively below existential quantifiers and a sharply bounded row index. The digit tests fit level eight. A whole graph sends a weight of positive cost $s$ to at most $\max(s,8)$, independently of the number of layers.')


page('09    /    Scope and bounds', 'From formulas to theories',
     r'The total must include the inductions that establish each conditional theorem. The following bounds also account for the original arithmetic application after substitution.')
head('Charge the internal inductions')
paragraph(r'With the positive graph of page 8, the scan gives $(336,335)$ for explicit body matrices and $(335,336)$ for the resulting graphs at calls. Both versions have the same bounds. The five open templates have maximum induction ranks $6,11,2,2,11$ for seed, growth, composition, normalization and clipping, respectively.')
paragraph(r'A path through an induction matrix reaches at most one open predicate leaf. The cost of the substituted weight and each intermediate graph is bounded by the final graph allowance in both polarities. Adding eleven quantifiers above a cost of 336 gives at most 347. Level 350 leaves room for the elementary coding argument. The output equivalences use ordinary first-order inferences.')
head('An alternative for strict prenex classes')
paragraph(r'For strict prenex classes, one can instead check all candidate digits. Let $D(c,j,x)$ mean that digit $j$ of $c$ is $x$, with the coding parameters fixed. Retain the endpoint tests. Replace the row condition by')
equation(r'\forall j<h\ \forall x,y,u<B\ \left((D(c,j,x)\wedge D(c,j+1,y)\wedge P(s+jL,t,u))\to y=x+u\right).',9.4)
paragraph(r'The least rank place exists by the comparison on page 8. Dividing by that place and taking the remainder modulo $B$ gives exactly one digit. Both divisions use bounded search for a greatest multiple. This proves equivalence under the coding hypotheses. The path to the negated child now has an existential tape followed by one universal block. Charge $\max(s,8)+2^d$ in the positive direction and one more in the dual.')
table([223, 138, 138], [
    ['Sufficient level for both goals', 'Depth 42', 'Depth 39'],
    ['Original graph, direct scan', '26,388,282,999,115', '3,298,538,815,819'],
    ['Universal digits, strict classes', '8,796,094,333,271', '1,099,512,938,839'],
    ['Positive rows, Buss classes', '350', '350']], fs=9.0, h=20.8)
small('For universal digits the maxima over body matrices and call graphs are 8,796,094,333,260 and 1,099,512,938,828, respectively by depth. The table adds eleven. The two revised definitions are paper estimates. Neither has a new LK replay or a Lean verification here.')
head('Why the relativized theorem needs at least level two')
paragraph(r'A level-one proof would transfer to $T_2^1$ with polynomial-time oracle functions. Substitute the graph of an oracle function from $[2n]$ to $[n]$, sending out-of-range answers to zero. Totality is immediate. Relativized witnessing would put collision search in polynomial local search (PLS), contradicting the oracle separation for WEAKPIGEON [2]. The lower bound uses the arbitrary oracle and gives no lower bound for primes.')


page('10    /    Reproduction', 'How to inspect the evidence',
     r'The proof data correspond to revision da6f04c. Run the following in lk/ with Python 3.12 and a C++17 compiler. Use a fresh program directory. The profile counter accompanies this report.')
head('Regenerate, replay and measure')
code('python3 prove.py --emit --jobs 2',
     'python3 -m repeated.compile_sections certs/program',
     'python3 -m repeated.verify certs/program',
     'steps=certs/program/steps.txt',
     'python3 -m repeated.measure "$steps" certs/wphp.lk certs/unbounded.lk',
     'python3 -m repeated.profile "$steps" certs/wphp.lk certs/unbounded.lk --test',
     'c++ -O3 -std=c++17 repeated/upper.cpp -o certs/upper',
     'certs/upper certs/wphp.lk',
     'certs/upper certs/unbounded.lk')
small('The test compares direct scans at depths 1, 2 and 3 with the profile recurrence. For depth 39 run python3 -m repeated.shorter certs/shorter and repeat the build inside certs/shorter. Append --depth39 to each upper command. The proof generators can take considerable time.')
head('Read a distant inference')
code('python3 -m repeated.inspect_lk "$steps" certs/unbounded.lk \\',
     '  --use wide 1 --at 1000000000000000 --at -1')
paragraph(r'Within the first wide application at depth 42, step $10^{15}$ introduces a conjunction from steps 999,999,999,999,997 and 999,999,999,999,999. The last local step, 5,190,229,253,642,703,746, is a cut. The index can also read a subformula by its path. A lookup shows what the program specifies there. Checking all earlier dependencies is a separate task.')
head('Source files and further reading')


def link(title, target, info):
    global y
    text(M, y+10, title, 'B', 8.67, TEAL, limit=C, url=target)
    y += 14
    paragraph(info, face='S', size=9, leading=12.8, color=DIM, gap=6)


link('The relativized weak pigeonhole principle and unbounded primes', BASE+'revision-17/idelta0-primes-proof.pdf',
     'Companion paper, revision 17. See §1.2 for compression, §§2–6 for averaging and §§7–9 for projection.')
link('Primitive extraction and the limits of replay', BASE+'lk/REPEATED.md',
     'Writer, indexed lookup, standalone arithmetic checks, shorter construction and accounting conventions.')
link('Summation schemas and their metaproof', BASE+'lk/admissibility.md',
     'Exact invariant, substitution, finite composition and links to the Lean declarations.')
link('Induction and cut counter', NOW+'lk/repeated/profile.py',
     'The new counter uses the two alternative cost estimates on pages 8–9.')
link('[1]  A. Beckmann and J. Johannsen, An Unexpected Separation Result in Linearly Bounded Arithmetic',
     'https://www.ifi.lmu.de/institut/personen/jjohannsen/jj_papers/linbasep.pdf',
     'See the definitions of strict formula classes, Buss’s closure convention and linearly bounded theories.')
link('[2]  L. A. Kołodziejczyk and N. Thapen, Approximate counting and NP search problems',
     'https://users.math.cas.cz/~thapen/APC_CPLS.pdf',
     'See §1.2, Figure 1 and §2 for relativized witnessing and the oracle separation from PLS.')
finish()
canvas.save()
