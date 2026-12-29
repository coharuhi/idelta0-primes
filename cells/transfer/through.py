"""One primitive proof from the local data to recovery of each column."""
from recover import *


class Through(Recovery,Selector,Route):
    def __init__(self,C):
        C.codes=V(6409)
        Route.__init__(self,C)
        self.init_catalog()
        self.init_recovery()

    def needs(self):return [*self.premises(),*self.value_links(),*self.constraints()]

    def arguments(self):
        return [*self.all_parameters(),*self.fields(),self.valbase,self.C.codes,*self.geometry()]

    def numeric(self):return [*self.all_inputs(),*self.extra(),self.space]

    def decoded(self):
        return self.recover(self.collect(self.recognize(),*self.value_links()),*self.constraints())


def prove(C):
    t=Through(C)
    decoded=t.decoded()
    proof=close([],t.needs(),decoded)
    return close(t.arguments(),t.numeric(),pack(*t.shown(),proof))


if __name__=='__main__':export(prove,*sys.argv[1:])
