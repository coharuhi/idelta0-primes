// Writer only. Replace every depth-one S declaration by an actual formula.
// Proof references point at fully derived sequents in the prefix.
#include <fstream>
#include <sstream>
#include <iostream>
#include <unordered_map>
#include <map>
#include <string>
#include <vector>
#include <array>
#include <stdexcept>
#include <cstring>
#include <cstdio>
using namespace std;

using args=array<int,4>;
int main(int argc,char **argv){
    if(argc!=3)return 2;
    string dir=argv[2];dir+="/";
    int count,extra;
    if(!(ifstream(dir+"adapter.txt")>>count>>extra))return 3;
    unordered_map<long long,int> calls;
    unordered_map<int,int> graph,ids;
    map<args,int> eq;
    ifstream links(dir+"links.txt");
    string op;
    while(links>>op){
        if(op=="call"){
            long long offset;
            links>>offset;links>>calls[offset];
        }else if(op=="graph"){
            int x;links>>x;links>>graph[x]>>ids[x];
        }else if(op=="eq"){
            args k;
            for(int &x:k)links>>x;
            links>>eq[k];
        }else throw runtime_error("bad record");
    }
    FILE *f=fopen(argv[1],"r");
    FILE *dest=fopen((dir+"suffix.lk").c_str(),"w");
    if(!f||!dest)return 4;
    char *buf=nullptr;size_t len=0;
    vector<int> xs{0},ps{0},fields;
    int steps=extra;
    long long offset=0,st=0;
    auto X=[&](int i){return (i<0?-1:1)*xs.at(abs(i));};
    int nc=0,ng=0,ni=0,ne=0;
    while(true){
        int n=getline(&buf,&len,f);
        if(n<0)break;
        auto at=offset;
        offset+=n;
        char *p=buf;
        while(*p>' ')++p;
        op.assign(buf,p-buf);
        fields.clear();
        while(*p==' '){
            ++p;int v=0,s=1;
            if(*p=='-'){s=-1;p++;}
            if(*p<'0'||*p>'9')throw runtime_error("bad integer");
            while(*p>='0'&&*p<='9')v=10*v+*p++-'0';
            fields.push_back(v*s);
        }
        if(op.size()==1&&strchr("v01+*R=<E|GS",op[0])){
            int j=xs.size();
            if(graph.count(j)){
                if(op!="S")throw runtime_error("wrong graph");
                xs.push_back(graph.at(j));ng++;
            }else{
                xs.push_back(++count);
                fprintf(dest,"%s",op.c_str());
                for(int x:fields)fprintf(dest," %d",op=="v"?x:X(x));
                fputc('\n',dest);
            }
        }else if(op=="end"){
            fprintf(dest,"end %d\n",ps.at(fields.at(0)));
        }else if(op=="keep"){
            fprintf(dest,"keep");
            for(int j=1;j<=extra;j++)fprintf(dest," %d",j);
            for(int j:fields)fprintf(dest," %d",ps.at(j));
            fputc('\n',dest);
            steps=extra;
            ps.resize(1);
            for(size_t j=0;j<fields.size();j++)ps.push_back(++steps);
        }else if(op=="sum"&&calls.count(at)){
            ps.push_back(calls.at(at));nc++;
        }else if(op=="id"&&ids.count(abs(fields.at(0)))){
            ps.push_back(ids.at(abs(fields.at(0))));ni++;
        }else if(op=="eq"&&ids.count(abs(fields.at(3)))){
            ps.push_back(eq.at({fields[0],fields[1],fields[2],fields[3]}));ne++;
        }else{
            int k=op=="and"||op=="cut"?2:
                (op=="or"||op=="w"||op=="c"||op=="all"||op=="ex"?1:0);
            fprintf(dest,"%s",op.c_str());
            for(int i=0;i<int(fields.size());i++){
                int x=fields[i];
                fprintf(dest," %d",i<k?ps.at(x):op=="pa"&&i==0?x:X(x));
            }
            fputc('\n',dest);
            ps.push_back(++steps);
            st++;
        }
    }
    if(ferror(f)||fclose(dest))throw runtime_error("I/O error");
    cout<<nc<<" calls "<<ng<<" graphs "<<ni<<" identity "<<ne<<" substitution\n";
    cout<<st<<" remaining body steps "<<count<<" total syntax nodes\n";
    return (nc==int(calls.size())&&ng==int(graph.size())&&ne==int(eq.size()))?0:1;
}
