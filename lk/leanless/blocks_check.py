"""One more exact representation of variable supports, aimed at fast
membership tests. Three levels of widths 128, 512 and 4096. Equal hashes
alone never identify two expressions or variable sets.
"""
from pathlib import Path
from leanless.packed import pack
import sys

BITS=r"""
// Intern immutable arrays, keeping index zero for the empty set.
template<class T>
struct Table {
    using U=uint32_t;
    struct Record { T data; U link; };
    deque<Record> data{{T{},0}};
    vector<U> heads=vector<U>(1<<17);
    const T& operator[](U key)const{return data[key].data;}
    static U hashkey(const T& key){
        uint64_t h=0;
        for(auto v:key)h=(h^v)*11995408973635179863ULL;
        h=(h^(h>>30))*0xbf58476d1ce4e5b9ull;
        h=(h^(h>>27))*0x94d049bb133111ebull;
        return U(h^(h>>31));
    }
    void grow(){
        heads.assign(heads.size()*2,0);
        for(U i=1;i<data.size();i++){
            auto &r=data[i];
            auto &h=heads[hashkey(r.data)&(heads.size()-1)];
            r.link=h;
            h=i;
        }
    }
    U intern(const T& key){
        if(key==T{})return 0;
        if(data.size()>2*heads.size())grow();
        U &h=heads[hashkey(key)&(heads.size()-1)];
        for(U i=h;i;i=data[i].link)if(data[i].data==key)return i;
        if(data.size()>=1u<<30)throw runtime_error("set limit");
        data.push_back({key,h});
        return h=U(data.size()-1);
    }
};
struct Bits {
    using U=uint32_t;
    using Block=array<U,4>;
    using Map=array<U,8>;
    inline static Table<Block> lo,mid;
    inline static Table<Map> hi;
    U root=0;
    bool none()const{return root==0;}
    bool test(unsigned i)const{
        if(i>=4096)throw runtime_error("bad variable");
        auto a=hi[root][i/512];
        auto b=mid[a][i/128%4];
        return (lo[b][i/32%4]>>(i%32))&1;
    }
    void put(unsigned i,bool on){
        if(i>=4096)throw runtime_error("bad variable");
        auto a=hi[root];
        auto b=mid[a[i/512]];
        auto c=lo[b[i/128%4]];
        U mask=1u<<(i%32);
        if(on)c[i/32%4]|=mask;else c[i/32%4]&=~mask;
        b[i/128%4]=lo.intern(c);
        a[i/512]=mid.intern(b);
        root=hi.intern(a);
    }
    void set(unsigned i){put(i,true);}
    void reset(unsigned i){if(test(i))put(i,false);}
    template<int K,bool meet> static U merge(U x,U y){
        if(x==y)return x;
        if(!x||!y)return meet?0:x|y;
        if constexpr(K==0)return meet?(x&y):(x|y);
        else{
            // The cache belongs to one fixed height and operation.
            struct Hit{U x=0,y=0,z=0;};
            static vector<Hit> cache(1u<<18);
            if(x>y)swap(x,y);
            auto &slot=cache[(x*479001599u+y*10000019u)&(cache.size()-1)];
            if(slot.x==x&&slot.y==y)return slot.z;
            auto &d=[]()->auto&{
                if constexpr(K==3)return hi;
                if constexpr(K==2)return mid;
                if constexpr(K==1)return lo;
            }();
            auto a=d[x],b=d[y],c=a;
            for(U k=0;k<c.size();k++)c[k]=merge<K-1,meet>(a[k],b[k]);
            U z=c==a?x:c==b?y:d.intern(c);
            slot={x,y,z};
            return z;
        }
    }
    Bits& operator|=(Bits b){root=merge<3,false>(root,b.root);return *this;}
    Bits operator|(Bits b)const{return Bits{merge<3,false>(root,b.root)};}
    Bits operator&(Bits b)const{return Bits{merge<3,true>(root,b.root)};}
};
"""

def blocks(src,path):
    pack(src,path)
    s=path.read_text()
    s=s[:s.index('struct Bits {')]+BITS+s[s.index('};',s.index('struct BitsHash {'))+2:]
    s=s.replace('unsigned vars;', 'Bits vars;')
    s=s.replace('    unordered_map<Bits,unsigned,BitsHash> supports;\n    deque<Bits> names;', '')
    s=s.replace('return names.at(node(i).vars);','return node(i).vars;')
    a=s.index('        const auto it=supports.')
    b=s.index('        objects.push_back',a)
    s=s[:a]+s[b:].replace('small,a,b,support','small,a,b,vars')
    s=s.replace('        if(t==x||!occurs(x,f))return f;','        if(t==x)return f;')
    s=s.replace('        auto [op,small,a,b,vars]=node(f);','''        if(!occurs(x,f))return f;
        auto [op,small,a,b,vars]=node(f);''')
    assert s.count('if(!occurs(x,f))return f;')==1
    s=s.replace('            keeps++;','''            keeps++;
            if(keeps%10==0)cerr<<steps<<" steps, "<<objects.size()<<" expressions"<<endl;''')
    s=s.replace('        return int(objects.size()-1);','''        if((objects.size()&((1u<<21)-1))==0){
            cerr<<objects.size()<<" expressions, blocks "<<Bits::lo.data.size()<<" "
                <<Bits::mid.data.size()<<" "<<Bits::hi.data.size()<<endl;
        }
        return int(objects.size()-1);''')
    path.write_text(s)

if __name__=='__main__':
    dest=Path(sys.argv[1])
    dest.mkdir(exist_ok=True,parents=True)
    for name in ['leanless/strict.cpp','prime_verify.cpp']:
        blocks(Path(name),dest/Path(name).name)
