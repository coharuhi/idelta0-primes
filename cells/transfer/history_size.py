"""One positive word can hold the requested slots of all short edits."""
from word_rows import WordTuning,Capacity,positive_num
from short import *


class HistoryTuning(WordTuning):
    def __init__(self,b):
        super().__init__(b)
        self.count+=1
        self.fit_history=Capacity(self.g).lemma(history=True)

    def assemble(self,*args):
        facts=super().assemble(*args)
        large,pl,_,match,paid,_,top=self.footprint
        ph=product(positive_num(6),lt_le(positive_num(64),large))
        fit=law(self.fit_history,self.h,self.H0,self.X,self.U,self.w,ph,pl,top,match,paid,self.wide,refl(self.w))
        return [*facts,fit]
