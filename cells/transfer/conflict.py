"""One derivation, from local table hypotheses to a contradiction."""
from through import Through
from whole import *


class Combined(EditProof,Through):
    def __init__(self,C):
        Through.__init__(self,C)
        self.prepare_edits()

    def guards(self):return [*self.numeric(),*self.numbers]

    def all_args(self):return [*self.arguments(),*self.word_params()]

    def criteria(self):return [*self.needs(),*self.word_inputs()]

    def conflict(self):
        return close([],self.criteria(),self.blocked(self.decoded()))


def prove(C):
    t=Combined(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
