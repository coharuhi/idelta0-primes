// Optional proof writer. Move a cut through a unique branch to an
// identity, checking every recomputed sequent and eigenvariable.
// The standard set checker must validate the output.
struct Op{string op,tail;List take;U give=0,eigen=0;int ar=0;};
struct Item{int src,left,right;List seq;};
deque<Op> rules(1);
deque<Item> ns(1);
bool has(const List &s,U f){return binary_search(s.begin(),s.end(),f);}
int makeItem(int src,int l,int r){
    auto&m=rules[src];List s;
    if(m.op=="or"){
      for(U f:ns[l].seq)if(f!=m.take[0]&&f!=m.take[1])s.push_back(f);
      if(s.size()==ns[l].seq.size())return 0;
    }else{
      for(int k=0;k<m.ar;k++){
        auto&q=ns[k?r:l].seq;
        if(!has(q,m.take[k]))return 0;
        for(U f:q)if(f!=m.take[k])s.push_back(f);
      }
    }
    if(m.give)s.push_back(m.give);
    if(m.eigen)for(U f:s)if(occurs(m.eigen,f))return 0;
    sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());
    ns.push_back({src,l,r,move(s)});return ns.size()-1;
}
long long gain(int id){
    auto &n=ns[id];auto&m=rules[n.src];
    if(m.op=="id"){
        auto &q=identities[n.seq[0]/2];return q.seq+q.args;
    }
    return sum(n.seq);
}
pair<long long,int> pushCut(int id,int k){
    auto& cut=ns[id];int u=k?cut.right:cut.left,v=k?cut.left:cut.right;
    U a=rules[cut.src].take[k];long long saved=gain(id);
    vector<pair<int,int>> path;
    while(ns[u].left){
        auto &p=ns[u];auto&m=rules[p.src];
        if(path.size()>160 || a==m.give)return {};
        bool L=has(ns[p.left].seq,a)&&a!=m.take[0]&&(m.op!="or"||a!=m.take[1]);
        bool R=p.right&&has(ns[p.right].seq,a)&&a!=m.take[1];
        if(L==R)return {};
        saved+=gain(u);path.emplace_back(u,R);
        u=R?p.right:p.left;
    }
    if(rules[ns[u].src].op!="id")return {};
    saved+=gain(u);
    for(auto it=path.rbegin();it!=path.rend();it++){
        auto&q=ns[it->first];v=makeItem(q.src,it->second?q.left:v,it->second?v:q.right);
        if(!v)return {};saved-=gain(v);
    }
    if(saved>0&&ns[v].seq==cut.seq)return {saved,v};
    return {};
}
int main(int argc,char**argv){
    zero=make('0');one=make('1');
    File goal,p;p.read(argv[2],goal.read(argv[1]));initialize();
    ifstream in(argv[2]);ofstream out(argv[3]);
    vector<int> idx(1);
    string row;int improvements=0;
    while(getline(in,row)){
        if(row.size()<2||row[1]==' '){out<<row<<"\n";continue;}
        istringstream input(row);string op;input>>op;if(op=="end")break;
        int n=(op=="and"||op=="cut")?2:(op=="or"||op=="all"||op=="ex");
        int l=0,r=0,v;if(n)input>>l;if(n==2)input>>r;
        string tail=row.substr(input.tellg());
        List args; if(n)while(input>>v)args.push_back(p.expression(v));
        int i=idx.size();
        rules.push_back({op,tail,{},0,0,n});auto&m=rules.back();
        if(n){
            U x=args[0];
            if(op=="cut")m.take={x,x^1};
            else if(op=="or"||op=="and"){m.take=args;m.give=op=="or"?yes(x,args[1]):both(x,args[1]);}
            else {
                m.take={sub(args[1],x,args[2])};
                m.give=op=="ex"?make('E',x,args[1]):all(x,args[1]);
                if(op=="all")m.eigen=args[2];
            }
        }
        int id=ns.size();ns.push_back({i,idx[l],idx[r],p.copy(i)});
        if(op=="cut"){
            auto opt=max(pushCut(id,0),pushCut(id,1));
            if(opt.first>0){id=opt.second;improvements++;}
        }
        idx.push_back(id);
    }
    vector<int> todo={idx.back()},serial(ns.size());
    int count=0;
    while(!todo.empty()){
        int u=todo.back();todo.pop_back();auto&n=ns[abs(u)];
        if(u>0){
            todo.push_back(-u);if(n.right)todo.push_back(n.right);if(n.left)todo.push_back(n.left);
        }else{
            int i=-u;check(!serial[i],"duplicate step");serial[i]=++count;
            auto&m=rules[n.src];out<<m.op;if(n.left)out<<" "<<serial[n.left];
            if(n.right)out<<" "<<serial[n.right];out<<m.tail<<"\n";
        }
    }
    out<<"end "<<count<<"\n";cout<<improvements<<" identities pruned; "<<count<<" steps\n";
}
