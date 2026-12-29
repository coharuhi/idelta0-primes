"""Generate memory-saving builds of the two C++ checkers.

Uses a hash table with chaining via existing expression indices. Compares every
field, including on hash collisions. Independent of writer interning. Variable
sets are still std::bitset<4096>, represented by 8 interned bitset<512>s.
"""
from pathlib import Path
import sys

BITS=r"""
struct Bits {
    using Word = bitset<512>;
    inline static deque<Word> words{Word{}};
    inline static unordered_map<Word, unsigned> index{{Word{},0}};
    array<unsigned,8> parts{};
    static unsigned intern(Word w){
        auto it=index.emplace(w,words.size());
        if(it.second)words.push_back(w);
        return it.first->second;
    }
    void set(unsigned k){
        Word w=words.at(parts.at(k/512));
        w.set(k%512);
        parts[k/512]=intern(w);
    }
    void reset(unsigned k){
        if(!test(k))return;
        Word w=words.at(parts.at(k/512));
        w.reset(k%512);
        parts[k/512]=intern(w);
    }
    bool test(unsigned k)const{return words.at(parts.at(k/512)).test(k%512);}
    bool none()const{for(auto k:parts)if(k)return false;return true;}
    bool operator==(const Bits& b)const{return parts==b.parts;}
    Bits& operator|=(const Bits& other){
        for(int i=0;i<8;i++){
            auto &a=parts[i];auto b=other.parts[i];
            if(a==b||!b)continue;
            if(!a)a=b;
            else{
                Word w=words[a]|words[b];
                if(w==words[b])a=b;
                else if(w!=words[a])a=intern(w);
            }
        }
        return *this;
    }
    Bits operator|(const Bits& other)const{Bits r=*this; r|=other;return r;}
    Bits operator&(const Bits& other)const{
        Bits r;
        for(int i=0;i<8;i++)r.parts[i]=intern(words[parts[i]]&words[other.parts[i]]);
        return r;
    }
};
struct BitsHash {
    size_t operator()(const Bits& bits)const{
        size_t h=0;
        for(auto x:bits.parts)h=(h*11995408973635179863ULL)^x;
        return h;
    }
};
"""
BUCKETS=r"""
    // Bucket zero denotes end of chain. Syntax ids start at one.
    static constexpr unsigned mask=(1u<<25)-1;
    vector<Id> heads=vector<Id>(mask+1);
    deque<Id> nextKey{0};
"""
FIND=r"""
        Id &head=heads[Hash{}(key)&mask];
        for(Id p=head;p!=0;p=nextKey[p]){
            auto &v=objects[p];
            if(v.op==op && v.a==a && v.b==b)return p;
        }"""
def convert(src,dest):
    s=src.read_text()
    def change(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    change('using Bits=bitset<4096>;',BITS)
    change('unordered_set<Bits> supports;', 'unordered_set<Bits,BitsHash> supports;')
    change('unordered_map<Key,Id,Hash> pool;',BUCKETS)
    change('        auto old=pool.find(key);\n        if(old!=pool.end())return old->second;',FIND)
    change('        pool.emplace(key,i);','        nextKey[i]=head; head=i;')
    change('        objects.push_back({op,small,a,b,support});',
           '        objects.push_back({op,small,a,b,support}); nextKey.push_back(0);')
    dest.write_text(s)
if __name__=='__main__':
    dest=Path(sys.argv[1]) if len(sys.argv)>1 else Path('certs/third')
    dest.mkdir(exist_ok=True,parents=True)
    for name in ['leanless/strict.cpp','prime_verify.cpp']:
        convert(Path(name),dest/Path(name).name)
