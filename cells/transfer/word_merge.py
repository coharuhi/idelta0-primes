"""Recover the actual short and long references via field evaluations."""
from competitor_merge import main,competitors
from tuned_merge import tune
import sys


def words(base):
    from word_rows import WordRows
    class WithWords(WordRows,competitors(base)):pass
    return WithWords


def finish_words(C,p):
    from word_rows import WordTuning
    return tune(C,p,factory=WordTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=words,finalize=finish_words)
