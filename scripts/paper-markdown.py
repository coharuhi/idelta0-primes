"""Produce the GitHub reading copy from OneShear.tex using Pandoc 3."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
src = (root / 'lk/leanless/OneShear.tex').read_text(encoding='utf-8')
macros = src[src.index(r'\newcommand{\I}'):src.index(r'\newcommand{\row}')]
macros += r'''
\newcommand{\sect}[2]{\section{#1 #2}}
\newcommand{\parthead}[1]{\subsection{#1}}
\newcommand{\row}[2]{\par\textbf{#1}\quad#2\par}
\newcommand{\lead}[1]{\textbf{#1}\quad}
\newcommand{\panel}[1]{\par#1\par}
'''
body = src[src.index('Suppose every one'):]
body = re.sub(r'^\{\\small\\sffamily\\color\{muted\}December.*$', '', body, flags=re.M)
body = body.replace('{\\small\n\\row{[1]}', '\n\\row{[1]}')
body = body.replace('\n}\n\\end{document}', '\n\\end{document}')
latex = macros + '\\begin{document}\n' + body
md = subprocess.check_output(
    ['pandoc', '-f', 'latex', '-t', 'gfm+tex_math_dollars', '--wrap=none'],
    input=latex, text=True)
if md.count('$$') != 2 * body.count(r'\['):
    raise ValueError('Check display equations in the conversion')
md = re.sub(r'\s*\$\$(.*?)\$\$\s*',
            lambda m: '\n\n$$\n' + m[1].strip() + '\n$$\n\n', md, flags=re.S)
md = re.sub(r'^(\*\*[^*\n]+\*\*)(?=\S)', r'\1 ', md, flags=re.M)
md = re.sub(r'^(#+) +', r'#\1 ', md, flags=re.M)
md = md.replace('Project source ' + chr(96) + 'idelta0-primes-proof.md' + chr(96),
                '[Archived manuscript](revision-17/idelta0-primes-proof.md)')
intro = '''# One shear per section

*A short sample and a fold for the weak pigeonhole principle*

[PDF](idelta0-primes-proof.pdf) · [LaTeX source](lk/leanless/OneShear.tex) · [Two numbers for a fold](two-numbers.pdf) · [Primitive LK replay](primitive/README.md)

December 2026 research draft. For the argument used by the existing formalization and the number-theoretic applications, see [revision 17](revision-17/idelta0-primes-proof.md).

'''
(root / 'idelta0-primes-proof.md').write_text(intro + md.strip() + '\n', encoding='utf-8')
