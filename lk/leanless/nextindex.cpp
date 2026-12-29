// Locate retained identities and the formula for the second bundle at a handoff.
// All recovered references are checked by the replay, which does not use this code.
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <cstring>
#include <map>
using namespace std;
int main(int argc,char **argv){
 if(argc!=4)return 2;
 int init=atoi(argv[1]), base=atoi(argv[2]), want=atoi(argv[3]);
 int syntax=init,n=base+1,serial=0,a=0,b=0,id=0,root=0;
 int last=0;map<pair<int,int>,int> t;
 char*buf=nullptr; size_t len=0;
 while(getline(&buf,&len,stdin)>0){
  if((buf[1]==' '||buf[1]=='\n')&&strchr("v01+*R=<E|",buf[0])){
   syntax++;
   if(buf[0]=='|'){
    char *e;int x=strtol(buf+2,&e,10),y=strtol(e+1,nullptr,10);
    a=x;b=y;t[{x,y}]=syntax;
   }
  }else if(!strncmp(buf,"keep ",5)){
    serial++;
    istringstream r(buf+5);vector<int> u;int v;
    while(r>>v)u.push_back(v);
    if(u.size()==size_t(base+13)){
      if(u[base+9]!=last)throw runtime_error("identity address");
      cerr<<"keep "<<serial<<" core "<<id<<" identity "<<last<<" first "<<u[base+11]<<"\n";
      if(!id)throw runtime_error("no core");
      t.clear();
      root=id;
    }else{
      cerr<<"final "<<serial<<" size "<<u.size()<<" closing proof ref "<<n<<"\n";
      cout<<syntax<<" "<<serial-1<<" "<<root<<" "<<base+10<<" "<<base+12<<" "<<u.size()<<"\n";
    }
    n=u.size();
  }else{
   n++;
   if(!strncmp(buf,"or ",3)){
     char*e;strtol(buf+3,&e,10);
     int x=strtol(e+1,&e,10),y=strtol(e+1,nullptr,10);
     id=t[{x,y}];last=n;
   }
   if(n==want&&!strncmp(buf,"and ",4)){
      int p,q,x,y;
      if(sscanf(buf+4,"%d %d %d %d",&p,&q,&x,&y)==4&&x==-a&&y==-b)
        cerr<<"possible conjunction "<<syntax<<" at checkpoint "<<serial<<"\n";
   }
  }
 }
 return ferror(stdin);
}
