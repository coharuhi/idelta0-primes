"""Generate C++ replayers with a shareable 4096-bit set of free variables.
The storage is independent of the CPython writer. At each level, an index
denotes an exact pair of halves. The pair (0,0) always has index zero.
"""
from pathlib import Path
from leanless.packed import pack
import sys

BITS=r"""
// A 32-bit leaf per group of 32 variables. Every nonleaf is two
// references, interned by exact equality in a table specific to its level.
struct Bits {
    using U=uint32_t;
    struct Cell { U left,right,prior; };
    struct Level {
        deque<Cell> cells{{0,0,0}};
        vector<U> heads=vector<U>(1u<<15);
        static U hashpair(U a,U b){
            uint64_t z=(uint64_t(a)<<32)+b;
            z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;
            z=(z^(z>>27))*0x94d049bb133111ebull;
            return U(z^(z>>31));
        }
        void grow(){
            heads.assign(heads.size()*2,0);
            for(U k=1;k<cells.size();k++){
                auto &e=cells[k];
                U &h=heads[hashpair(e.left,e.right)&(heads.size()-1)];
                e.prior=h;
                h=k;
            }
        }
        U join(U a,U b){
            if(!a&&!b)return 0;
            if(cells.size()>2*heads.size())grow();
            U &h=heads[hashpair(a,b)&(heads.size()-1)];
            for(U k=h;k;k=cells[k].prior){
                if(cells[k].left==a&&cells[k].right==b)return k;
            }
            if(cells.size()>=1u<<30)throw runtime_error("set limit");
            cells.push_back({a,b,h});
            return h=cells.size()-1;
        }
    };
    static Level level[7];
    U root=0;
    static U put(U x,unsigned i,int k,bool on){
        if(k<0){
            U mask=1u<<(i%32);
            return on?(x|mask):(x&~mask);
        }
        auto p=level[k].cells.at(x);
        if((i>>(5+k))&1)p.right=put(p.right,i,k-1,on);
        else p.left=put(p.left,i,k-1,on);
        return level[k].join(p.left,p.right);
    }
    void set(unsigned i){
        if(i>=4096)throw runtime_error("bad variable");
        root=put(root,i,6,true);
    }
    void reset(unsigned i){if(test(i))root=put(root,i,6,false);}
    bool test(unsigned i)const{
        if(i>=4096)throw runtime_error("bad variable");
        U x=root;
        for(int k=6;k>=0 && x;k--){
            auto p=level[k].cells.at(x);
            x=((i>>(5+k))&1)?p.right:p.left;
        }
        return (x>>(i%32))&1;
    }
    bool none()const{return root==0;}
    static U merge(U x,U y,int k,bool meet){
        if(x==y)return x;
        if(!x||!y)return meet?0:x|y;
        if(k<0)return meet?(x&y):(x|y);
        // Hash collisions evict memoized values. A hit requires both
        // arguments, the level and the operation to match exactly.
        struct Memo{U a=0,b=0,c=0;int mode=0;};
        static vector<Memo> memory(1u<<20);
        int mode=k+8*int(meet);
        if(x>y)swap(x,y);
        auto &m=memory[(x*479001599u+y*10000019u+mode*4711u)&(memory.size()-1)];
        if(m.a==x && m.b==y && m.mode==mode)return m.c;
        auto p=level[k].cells.at(x),q=level[k].cells.at(y);
        U a=merge(p.left,q.left,k-1,meet),b=merge(p.right,q.right,k-1,meet);
        U c=a==p.left&&b==p.right?x:a==q.left&&b==q.right?y:level[k].join(a,b);
        m={x,y,c,mode};
        return c;
    }
    Bits& operator|=(Bits b){root=merge(root,b.root,6,false);return *this;}
    Bits operator|(Bits b)const{return Bits{merge(root,b.root,6,false)};}
    Bits operator&(Bits b)const{return Bits{merge(root,b.root,6,true)};}
};
Bits::Level Bits::level[7];
"""

def compact(src,path):
    pack(src,path)
    s=path.read_text()
    s=s[:s.index('struct Bits {')]+BITS+s[s.index('};',s.index('struct BitsHash {'))+2:]
    s=s.replace('unsigned vars;', 'Bits vars;')
    s=s.replace('    unordered_map<Bits,unsigned,BitsHash> supports;\n    deque<Bits> names;', '')
    s=s.replace('return names.at(node(i).vars);','return node(i).vars;')
    a=s.index('        const auto it=supports.')
    b=s.index('        objects.push_back',a)
    s=s[:a]+s[b:].replace('small,a,b,support','small,a,b,vars')
    s=s.replace('            keeps++;','''            keeps++;
            if(keeps%10==0){
                size_t cells=0;
                for(auto& d:Bits::level)cells+=d.cells.size();
                cerr<<steps<<" steps, "<<objects.size()<<" expressions, "<<cells<<" set nodes"<<endl;
            }''')
    s=s.replace('        return int(objects.size()-1);','''        if((objects.size()&((1u<<22)-1))==0){
            cerr<<objects.size()<<" expressions, set nodes per level";
            for(auto& d:Bits::level)cerr<<" "<<d.cells.size();
            cerr<<endl;
        }
        return int(objects.size()-1);''')
    path.write_text(s)

if __name__=='__main__':
    dest=Path(sys.argv[1])
    dest.mkdir(exist_ok=True,parents=True)
    for name in ['leanless/strict.cpp','prime_verify.cpp']:
        compact(Path(name),dest/Path(name).name)
