// Locate a *literal* identity retained by the last keep in the shared proof.
// All links are rechecked by the final verifier. This is writer code only.
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <string>
#include <deque>
#include <vector>
#include <sstream>
#include <iostream>
using namespace std;
int main(int argc,char **argv){
    if(argc!=2)return 2;
    FILE *f=fopen(argv[1],"r");
    if(!f)return 3;
    int syntax=0,n=0,keep=0,root=0;
    string last;
    deque<pair<string,int>> rows;
    char *buf=nullptr;size_t len=0;
    long long offset;
    while(true){
        offset=ftello(f);
        if(getline(&buf,&len,f)<0)break;
        if(buf[1]==' '||buf[1]=='\n'){
            if(string("01v=+*<RE|").find(buf[0])!=string::npos){
                syntax++;
                if(buf[0]=='|'){
                    if(rows.size()>=256)rows.pop_front();
                    rows.emplace_back(buf+2,syntax);
                }
                continue;
            }
        }
        if(!strncmp(buf,"keep ",5)){
            keep++;istringstream parser(buf+5);int x;vector<int> a;
            while(parser>>x)a.push_back(x);
            if(a.size()!=11||a[9]!=n||last.substr(0,3)!="or ")return 4;
            n=a.size();
            auto s=last.substr(last.find(' ',3)+1);
            root=0;
            for(auto &e:rows)if(e.first==s)root=e.second;
            if(!root)return 5;
        }else if(!strncmp(buf,"end ",4)){
            cout<<syntax<<" "<<keep<<" "<<root<<" "<<atoi(buf+4)<<" "<<offset<<endl;
            return 0;
        }else{
            n++;
            if(buf[0]=='o')last=buf;
        }
    }
    return 6;
}
