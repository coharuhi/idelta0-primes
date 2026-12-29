"""Generate an untrusted optimizer recording repeated proof conclusions.
A redirected proof is always replayed afresh against the original goal.
"""
from pathlib import Path
import sys

CODE=r"""
    // Up to four exact comparisons per lookup. A lost cache entry only
    // affects compression. The key is the entire sorted sequent.
    struct Slot { uint32_t line=0,stamp=0; };
    vector<Slot> prior=vector<Slot>(1u<<23);
    string dir;
    size_t chunk=0,startstep=0,aliases=0;
    ofstream found;
    void restart(){
        if(chunk){
            found.close();require(found.good(),"alias write");
            cerr<<"chunk "<<chunk<<" substitutions "<<aliases<<endl;
        }
        ++chunk;aliases=0;startstep=steps;
        found.open(dir+"/"+to_string(chunk)+".aliases",ios::binary);
        require(found.good(),"alias open");
    }
    void reuse(const List& out){
        uint64_t h=1;
        for(int i:out)h=(h+uint32_t(i))*0x9e3779b97f4a7c15ULL;
        size_t k=(h^(h>>37))&(prior.size()-1);
        for(int i=0;i<4;i++){
            Slot &s=prior[k^i];
            if(!s.line||s.stamp!=keeps){
                s={uint32_t(sequents.size()),uint32_t(keeps)};
                return;
            }
            if(proof(s.line)==out){
                uint32_t pair[2]={uint32_t(steps+1-startstep),s.line};
                found.write((char*)pair,sizeof(pair));
                ++aliases;
                return;
            }
        }
        prior[k]={uint32_t(sequents.size()),uint32_t(keeps)};
    }
"""

def extend(folder):
    s=(folder/'recycle.cpp').read_text()
    s=s.replace('    void collect(Id& target){',CODE+'    void collect(Id& target){\n        restart();')
    s=s.replace('        sequents.push_back(move(out));','        reuse(out);sequents.push_back(move(out));')
    s=s.replace('argc==3||argc==4','argc==5').replace('if(argc==4)checker.openPlan(argv[3]);','checker.dir=argv[4];checker.restart();checker.openPlan(argv[3]);')
    s=s.replace('cout<<"OK  "','checker.found.close();require(checker.found.good(),"alias write");\n        cerr<<"chunk "<<checker.chunk<<" substitutions "<<checker.aliases<<endl;\n        cout<<"analysis  "')
    (folder/'reuse.cpp').write_text(s)


if __name__=='__main__':extend(Path(sys.argv[1]))
