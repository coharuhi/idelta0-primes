"""Unify the three prediction menus and remove the abstract score entries."""
from word_merge import main,words,finish_words
import sys


def queried(base):
    from query_rows import QueryRows
    class WithQueries(QueryRows,words(base)):pass
    return WithQueries


if __name__=='__main__':main(*sys.argv[1:],extend=queried,finalize=finish_words)
