// Writer for a single ordinary proof of the conjunction of the replaced rules.
// Read already emitted declarations. Recover universal closures and specialize
// the link table in reverse by eigenvariable generalization, then conjoin.
// The standalone proof checker sees no special instruction.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <fstream>
#include <sstream>
#include <iostream>
#include <stdexcept>
using namespace std;
struct Node {char op;int x,y;};
vector<Node> X{{0,0,0}};
int syntax=0,n=0;
vector<int> calls;
size_t at=0;
ofstream tail;
void need(bool x){if(!x)throw runtime_error("unexpected proof shape");}
int closeGoal(int f,int count){
    need(f<0);
    Node a=X.at(-f);
    if(count==1){
        int p=calls.at(at++);
        vector<Node> binders;
        while(f<0){
            a=X.at(-f);
            need(a.op=='E');
            binders.push_back(a);
            f=-a.y;
        }
        need(X.at(f).op=='|');
        while(!binders.empty()){
            a=binders.back();binders.pop_back();
            tail<<"all "<<p<<" "<<a.x<<" "<<-a.y<<" "<<a.x<<"\n";
            p=++n;
        }
        return p;
    }
    need(a.op=='|');
    int left=closeGoal(-a.x,1);
    int right=closeGoal(-a.y,count-1);
    tail<<"and "<<left<<" "<<right<<" "<<-a.x<<" "<<-a.y<<"\n";
    return ++n;
}
void writeGoal(string file,int top){
    vector<int> remap(X.size());
    remap.at(abs(top))=1;
    for(int k=syntax;k>0;--k){
        if(!remap[k])continue;
        auto [op,x,y]=X.at(k);
        if(op=='v'||op=='0'||op=='1')continue;
        remap.at(abs(x))=remap.at(abs(y))=1;
    }
    ofstream out(file);
    auto id=[&](int i){return (i<0?-1:1)*remap.at(abs(i));};
    int j=0;
    for(int i=1;i<=syntax;i++)if(remap[i]){
        auto [op,x,y]=X.at(i);
        remap[i]=++j;
        out<<op;
        if(op=='v')out<<" "<<x;
        else if(op!='0'&&op!='1')out<<" "<<id(x)<<" "<<id(y);
        out<<"\n";
    }
    out<<"goal "<<id(top)<<"\n";
    out.close();
    need(out.good());
    cerr<<"goal "<<j<<" declarations\n";
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    string d=argv[1]; d+="/";
    int wanted=atoi(argv[2]);
    int first=0,second=0;
    need(bool(ifstream(d+"core.txt")>>first));
    int finalCount,extra;
    need(bool(ifstream(d+"adapter.txt")>>finalCount>>extra));
    X.reserve(finalCount+2);
    char *buf=nullptr; size_t len=0;
    int serial=0;
    while(getline(&buf,&len,stdin)>0){
        if((buf[1]==' '||buf[1]=='\n')&&strchr("v01+*R=<E|",buf[0])){
            int x=0,y=0;
            if(buf[1]==' '){
                char *z;
                x=strtol(buf+2,&z,10);
                if(*z==' ')y=strtol(z+1,nullptr,10);
            }
            X.push_back({buf[0],x,y});
            syntax++;
        }else if(!strncmp(buf,"keep ",5)){
            n=0;
            for(char *p=buf;*p;p++)n+=(*p==' ');
            serial++;
        }else{
            n++;
            if(syntax>first&&n==wanted&&!strncmp(buf,"and ",4)){
                int p,q,x,y;
                need(sscanf(buf+4,"%d %d %d %d",&p,&q,&x,&y)==4);
                if(X.back().op=='|'&&X.back().x==-x&&X.back().y==-y)second=syntax;
            }
        }
    }
    free(buf);
    cerr<<"read "<<syntax<<" declarations, "<<serial<<" keep lists, roots "<<first<<" "<<second<<"\n";
    need(!ferror(stdin)&&syntax==finalCount&&second>first&&n==extra);
    ifstream links(d+"links.txt");
    string s;
    while(getline(links,s)){
        if(s.rfind("call ",0)==0)calls.push_back(stoi(s.substr(s.rfind(' ')+1)));
    }
    need(calls.size()==238);
    tail.open(d+"close.lk");
    int p=closeGoal(-first,170);
    int q=closeGoal(-second,68);
    tail<<"| "<<first<<" "<<second<<"\nand "<<p<<" "<<q<<" "<<-first<<" "<<-second<<"\nend "<<++n<<"\n";
    tail.close();
    need(tail.good()&&at==238);
    X.push_back({'|',first,second});
    syntax++;
    writeGoal(d+"joint.goal",-syntax);
}
