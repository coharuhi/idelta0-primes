"""One local implication. Check every guard and the literal contradiction."""
from audit_through import Audit as Through
from audit_whole import Words
import sys


class Audit(Words,Through):
    def claim(self,part):
        row,score,_,rest=self.public(part)
        assert rest==self.close([],[*self.needs(row),*self.word_inputs(score)],self.lt(self.zero,self.zero))
        assert self.bounded[abs(rest)]
        print('Local data, both least edits and the contradiction confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
