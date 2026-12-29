#pragma once
#include <vector>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <algorithm>
#include <memory>
#include <utility>
#include <cstring>

// Storage used by the untrusted generator. A table bucket holds an index.
// Every equality test compares full keys, including both references.
namespace compact {
using U=uint32_t;
using Wide=uint64_t;
inline U hash64(Wide z){
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return U(z^(z>>31));
}
inline Wide fields(U a,U b){return Wide(a)<<32 | b;}

template<class T> struct Pages{
    static constexpr int shift=15;
    static constexpr U span=1u<<shift;
    std::vector<std::unique_ptr<T[]>> pages;
    U size=0;
    T& operator[](U i)const{return pages[i>>shift][i&(span-1)];}
    U push(const T& t){
        if(size>=1u<<30)throw std::runtime_error("index overflow");
        if(!(size&(span-1)))pages.push_back(std::make_unique<T[]>(span));
        (*this)[size]=t;
        return size++;
    }
};
template<class T> struct Pool {
    Pages<T> all;
    std::vector<U> keys;
    Pool():keys(1<<14){all.push({});}
    U locate(const T& t)const{
        U mask=keys.size()-1,i=t.hash()&mask;
        while(keys[i]&&!(all[keys[i]]==t))i=(i+1)&mask;
        return i;
    }
    void grow(){
        keys.assign(keys.size()*2,0);
        for(U i=1;i<all.size;i++)keys[locate(all[i])]=i;
    }
    U find(const T&t)const{return keys[locate(t)];}
    U insert(const T&t){
        U i=locate(t);
        if(!keys[i]){
            if(all.size*10ull>=keys.size()*7ull){grow();i=locate(t);}
            keys[i]=all.push(t);
        }
        return keys[i];
    }
};

struct Pair{
    U x,y;
    U hash()const{return hash64(fields(x,y));}
    bool operator==(const Pair&t)const{return x==t.x&&y==t.y;}
};
// A support is a binary tree over 128 words of 32 bits. Empty subtrees
// are zero at every height. Nonempty leaves are stored as immediate values.
struct Supports {
    Pool<Pair> pool;
    struct Cache{U a=0,b=0,c=0;int height=0;};
    std::vector<Cache> cache=std::vector<Cache>(1u<<18);
    U node(U a,U b){return (a|b)?pool.insert({a,b}):0;}
    U bit(U i){
        if(i>=4096)throw std::runtime_error("variable out of range");
        U x=1u<<(i&31);
        for(int j=5;j<12;j++)x=i&(1u<<j)?node(0,x):node(x,0);
        return x;
    }
    bool has(U s,U v)const{
        for(int j=11;j>=5&&s;j--){
            auto p=pool.all[s];s=(v&(1u<<j))?p.y:p.x;
        }
        return (s>>(v&31))&1;
    }
    U combine(U a,U b,int j=11,bool subtract=false){
        if(!a)return subtract?0:b;
        if(!b)return a;
        if(a==b)return subtract?0:a;
        if(j<5)return subtract?(a&~b):(a|b);
        const U code=a|(U(subtract)<<31);
        Cache& c=cache[hash64(fields(code,b))&(cache.size()-1)];
        if(c.a==code&&c.b==b&&c.height==j)return c.c;
        auto p=pool.all[a],q=pool.all[b];
        U l=combine(p.x,q.x,j-1,subtract),r=combine(p.y,q.y,j-1,subtract);
        U result=node(l,r);
        c={code,b,result,j};
        return result;
    }
    void dump(U s,U*dest,int n=128)const{
        if(!s)return;
        if(n==1){dest[0]=s;return;}
        auto p=pool.all[s];
        dump(p.x,dest,n/2);dump(p.y,dest+n/2,n/2);
    }
    U load(const U*src,int n=128){
        if(n==1)return *src;
        return node(load(src,n/2),load(src+n/2,n/2));
    }
};
}
