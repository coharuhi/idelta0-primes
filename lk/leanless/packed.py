"""Generate C++ replayers with packed sequent storage and 32-bit support
references. No mathematical change to either checker. The strict replay
still rejects every extended instruction, even when it would be unused.
"""
import sys
from pathlib import Path
from leanless.small_ram import convert

DATA=r"""
// One flat list of signed formula ids. offsets[i] is the position *after*
// sequent i. Zero is reserved and never denotes a proof.
struct Lines {
    deque<size_t> offsets{0};
    deque<Id> entries;
    size_t size()const{return offsets.size();}
    void push_back(const List& row){
        entries.insert(entries.end(),row.begin(),row.end());
        offsets.push_back(entries.size());
    }
    List operator[](size_t i)const{
        auto a=entries.begin()+offsets.at(i-1),b=entries.begin()+offsets.at(i);
        return List(a,b);
    }
};
"""

def pack(src,path):
    convert(src,path)
    s=path.read_text()
    def change(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    change('const Bits* vars;', 'unsigned vars;')
    change('unordered_set<Bits,BitsHash> supports;',
        'unordered_map<Bits,unsigned,BitsHash> supports;\n    deque<Bits> names;')
    change('0,0,nullptr}};', '0,0,0}};')
    change('return *node(i).vars;', 'return names.at(node(i).vars);')
    change('const auto* support=&*supports.insert(vars).first;',
       '''const auto it=supports.emplace(vars,names.size());
        if(it.second)names.push_back(vars);
        unsigned support=it.first->second;''')
    change('struct Verifier:Signature {',DATA+'\nstruct Verifier:Signature {')
    change('vector<List> sequents;', 'Lines sequents;')
    change('const List& proof(int ref)const{','List proof(int ref)const{')
    change('vector<List> next(1);\n            next.reserve(a.size()+1);','Lines next;')
    change('sequents.swap(next);','sequents=move(next);')
    change('sequents={{}};', 'sequents=Lines{};')
    change('List expr;', 'deque<Id> expr;')
    path.write_text(s)

if __name__=='__main__':
    dest=Path(sys.argv[1])
    dest.mkdir(exist_ok=True,parents=True)
    for name in ['leanless/strict.cpp','prime_verify.cpp']:
        pack(Path(name),dest/Path(name).name)
