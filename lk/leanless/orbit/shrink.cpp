// A reversible storage filter for lines of signed integers. Recognizes
// arities and local reference scales. No verification decisions here.
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <stdexcept>
#include <cstdio>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;

using I=long long;
struct Format{const char*tag;int args;int proofs;};
Format table[]={
 {"0",0,-1},{"1",0,-1},{"v",1,-1},{"+",2,-1},{"*",2,-1},{"=",2,-1},
 {"<",2,-1},{"R",2,-1},{"|",2,-1},{"E",2,-1},{"id",1,0},{"refl",1,0},
 {"eq",4,0},{"pa",4,0},{"ind",2,0},{"w",2,1},{"c",2,1},{"cut",3,2},
 {"or",3,1},{"and",4,2},{"all",4,1},{"ex",4,1},{"keep",-1,0},{"end",1,1}
};
void put(I x){
    if(x<0)throw runtime_error("negative field");
    while(x>=128){putchar_unlocked(int(x&127)|128);x>>=7;}
    putchar_unlocked(int(x));
}
I get(){
    I v=0;
    for(int i=0;i<42;i+=7){
        int c=getchar_unlocked();if(c==EOF)throw runtime_error("unexpected eof");
        v|=I(c&127)<<i;
        if(c<128)return v;
    }
    throw runtime_error("invalid length");
}
int main(int argc,char**argv){
    bool encode=argc==4&&string(argv[1])=="encode";
    if(!encode&&!(argc==2&&string(argv[1])=="decode"))return 2;
    setvbuf(stdin,nullptr,_IOFBF,1024*1024);setvbuf(stdout,nullptr,_IOFBF,1024*1024);
    I s,p;
    if(encode){put(s=atoll(argv[2]));put(p=atoll(argv[3]));}else{s=get();p=get();}
    I base=s;
    char *buf=nullptr;size_t len=0;
    while(true){
        int op=0,k=0;const char *here=nullptr,*end=nullptr;
        if(encode){
            auto n=getline(&buf,&len,stdin);if(n<0)break;
            if(n<2||buf[n-1]!='\n')throw runtime_error("line");
            here=buf;end=buf+n-1;while(here<end&&*here!=' ')++here;
            for(;op<int(size(table));op++)
                if(strlen(table[op].tag)==size_t(here-buf)&&!memcmp(buf,table[op].tag,here-buf))break;
            if(op==int(size(table)))throw runtime_error("tag");
            putchar_unlocked(op);k=table[op].args;
            if(k<0)put(k=count(here,end,' '));
        }else{
            op=getchar_unlocked();if(op==EOF)break;
            if(op>=int(size(table)))throw runtime_error("opcode");
            k=table[op].args;
            if(k<0){I n=get();if(n>10000000)throw runtime_error("fields");k=int(n);}
            fputs_unlocked(table[op].tag,stdout);
        }
        for(int j=0;j<k;j++){
            bool proof=j<table[op].proofs||op==22;
            I hi=proof?p:s,lo=proof?0:base;
            if(encode){
                I x=0;
                if(here==end||*here++!=' ')throw runtime_error("field");
                auto r=from_chars(here,end,x);
                if(r.ec!=errc{}||x< -2147483647||x>2147483647)throw runtime_error("integer");
                here=r.ptr;
                I z=abs(x),a=z-lo,b=hi-z;
                // Two local origins, plus absolute values for small integers.
                I index=0,d=z;
                if(a>=0&&a<d){index=1;d=a;}
                if(b>=0&&b<d){index=2;d=b;}
                put((3*d+index)*2+(x<0));
            }else{
                I u=get(),mode=(u>>1)%3,d=u/6;
                I x=mode==0?d:mode==1?lo+d:hi-d;
                if(x<0||x>2147483647)throw runtime_error("reference range");
                char a[30];*a=' ';
                auto q=to_chars(a+1,a+30,(u&1)?-x:x);
                fwrite_unlocked(a,1,q.ptr-a,stdout);
            }
        }
        if(!encode)putchar_unlocked('\n');
        else if(here!=end)throw runtime_error("wrong arity");
        if(table[op].proofs<0)++s;
        else if(op==22)p=k;
        else ++p;
    }
    free(buf);
    return ferror(stdin)||fflush(stdout);
}
