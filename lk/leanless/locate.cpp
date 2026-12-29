// Recover the last checkpoint's tower core. The replay has no dependence on this tool.
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <cstring>
using namespace std;
void need(bool x){ if(!x)throw runtime_error("unexpected checkpoint in proof"); }
int main(int argc,char **argv){
 if(argc!=5)return 2;
 int syntax=atoi(argv[1]),base=atoi(argv[2]),h=atoi(argv[3]),count=atoi(argv[4]);
 int n=base+h-1,serial=0,root=0,latest=0,addr=0;
 int a=0,b=0,id=0;
 char*buf=nullptr; size_t len=0;
 while(getline(&buf,&len,stdin)>0){
  if((buf[1]==' '||buf[1]=='\n')&&strchr("v01+*R=<E|",buf[0])){
   syntax++;
   if(buf[0]=='|'){
    char *e;
    a=strtol(buf+2,&e,10);b=strtol(e+1,nullptr,10);id=syntax;
   }
  }else if(!strncmp(buf,"keep ",5)){
    istringstream r(buf+5);vector<int> u;int v;
    while(r>>v)u.push_back(v);
    if(u.size()==size_t(base+10+2*h)){
      need(u[base+9]==addr&&latest!=0);
      serial++;
      root=latest;
    }else{
      need(serial==63&&int(u.size())==count);
      cout<<syntax<<" "<<count<<" "<<root<<" "<<base+9+2*h;
      for(int j=1;j<h;j++)cout<<" "<<base+10+2*j;
      cout<<" "<<base+10<<"\n";
    }
    n=u.size();
  }else{
   n++;
   if(!strncmp(buf,"or ",3)){
     char*e;strtol(buf+3,&e,10);
     int x=strtol(e+1,&e,10),y=strtol(e+1,nullptr,10);
     if(a==x&&b==y){addr=n;latest=id;}
   }
  }
 }
 return ferror(stdin);
}
