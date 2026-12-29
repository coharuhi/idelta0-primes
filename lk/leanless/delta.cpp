// Lossless text filter for storage only. Neither understands nor checks LK.
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>
#include <stdexcept>
using namespace std;

int main(int argc,char **argv){
    if(argc!=2||(string(argv[1])!="encode"&&string(argv[1])!="decode"))return 2;
    bool encode=string(argv[1])=="encode";
    unordered_map<string,vector<long long>> states;
    char *buf=nullptr; size_t len=0;
    string out;
    while(true){
        auto n=getline(&buf,&len,stdin);
        if(n<0)break;
        if(!n||buf[n-1]!='\n')throw runtime_error("truncated line");
        const char *p=buf,*end=buf+n-1;
        while(p<end&&*p!=' ')++p;
        out.assign(buf,p-buf);
        auto &prev=states[out];
        size_t k=0;
        while(p!=end){
            if(*p++!=' ')throw runtime_error("bad record");
            long long x=0;
            auto r=from_chars(p,end,x);
            if(r.ec!=errc{}||x< -10000000000LL||x>10000000000LL)
                throw runtime_error("bad integer");
            p=r.ptr;
            if(k==prev.size())prev.push_back(0);
            long long &z=prev[k++],t;
            if(encode){
                t=2*(abs(x)-z)+(x<0);
                z=abs(x);
            }else{
                bool neg=x%2!=0;
                z+=(x-neg)/2;
                if(z<0||z>5000000000LL)throw runtime_error("bad magnitude");
                t=neg?-z:z;
            }
            char a[40];
            out.push_back(' ');
            auto b=to_chars(a,a+40,t);
            out.append(a,b.ptr-a);
        }
        out.push_back('\n');
        if(fwrite(out.data(),1,out.size(),stdout)!=out.size())return 3;
    }
    free(buf);
    return ferror(stdin)||fflush(stdout);
}
