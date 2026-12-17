// Conservative size bound for repeated.stream --share. This is a measurement
// tool on an already verified certificate. No proof checker imports it.
// See REPEATED.md for the counting argument and the expansion conventions.
#include <algorithm>
#include <array>
#include <charconv>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <set>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>
using namespace std;

using Wide = __uint128_t;
using Mask = __uint128_t;

void print(Wide n) {
    if (n >= 10) print(n / 10);
    cout << int(n % 10);
}

Wide add(Wide a, Wide b) {
    if (a + b < a) throw overflow_error("sum");
    return a + b;
}

Wide product(Wide a, Wide b) {
    if (a && (a * b) / a != b) throw overflow_error("product");
    return a * b;
}

struct Node {
    char op;
    int a, b, height;
};

struct Request {
    char kind;
    int formula, i, r;
    bool reuse = false;
};

struct Source {
    vector<Node> nodes{{}};
    vector<array<int,10>> graphs;
    vector<int> sign;
    vector<Request> requests;
    array<Mask,4096> variable{};
    vector<Mask> support;
    int bits = 0;
    Wide plain = 0;

    int name(int i) const {
        if (nodes.at(i).op != 'v') throw runtime_error("variable required");
        return nodes[i].a;
    }

    void remember(int i) {
        Mask& bit = variable.at(name(i));
        if (!bit) {
            if (bits == 128) throw runtime_error("more than 128 weight variable names");
            bit = Mask(1) << bits++;
        }
    }

    void read(istream& in) {
        string row;
        bool done = false;
        set<array<int,4>> weights;
        while (getline(in,row)) {
            if (done || row.empty()) throw runtime_error("trailing data or blank line");
            size_t space = row.find(' ');
            auto tag = string_view(row).substr(0,space);
            if (tag == "end") { done = true; continue; }
            if (tag == "keep") continue;
            array<int,10> x{};
            int k = 0, polarity = 1;
            if (space != string::npos) {
                const char* p = row.data()+space+1;
                const char* end = row.data()+row.size();
                while (p < end) {
                    if (k >= 10) throw runtime_error("arity");
                    auto [q,err] = from_chars(p,end,x[k]);
                    if (err != errc() || x[k] == INT_MIN || (q != end && *q != ' '))
                        throw runtime_error("argument");
                    polarity = x[k] < 0 ? -1 : 1;
                    x[k] = abs(x[k]);
                    ++k;
                    if (q == end) break;
                    p = q+1;
                }
            }
            char op = row[0];
            if (tag.size()==1 && op!='w' && op!='c') {
                if (op=='S' || op=='G') {
                    remember(x[7]);
                    remember(x[8]);
                    nodes.push_back({op,int(graphs.size()),x[9],1+nodes.at(x[9]).height});
                    graphs.push_back(x);
                    sign.push_back(polarity);
                } else {
                    int h = 0;
                    if (op=='|') h = max(nodes.at(x[0]).height,nodes.at(x[1]).height);
                    if (op=='E') h = nodes.at(x[1]).height;
                    nodes.push_back({op,x[0],x[1],h});
                }
            } else if (tag=="sum" || tag=="wide") {
                remember(x[6]);
                remember(x[7]);
                bool reuse = !weights.insert({op,x[6],x[7],polarity*x[8]}).second;
                requests.push_back({op,x[8],name(x[6]),name(x[7]),reuse});
            } else if ((tag=="id" || tag=="eq") && k && nodes.at(x[k-1]).height) {
                requests.push_back({op,x[k-1],-1,-1});
            } else ++plain;
        }
        if (!done || in.bad()) throw runtime_error("incomplete input");

        // Only the variable names bound by a weight can have changed on
        // the way down. Project the free-variable sets onto those names.
        support.reserve(nodes.size());
        support.push_back(0);
        for (size_t j=1; j<nodes.size(); ++j) {
            auto [op,a,b,h] = nodes[j];
            Mask mask;
            if (op=='v') mask = variable.at(a);
            else if (op=='E') mask = support.at(b) & ~support.at(a);
            else if (op=='S' || op=='G') {
                auto& g = graphs.at(a);
                mask = support.at(b) & ~(support.at(g[7]) | support.at(g[8]));
                for (int i=0; i<7; ++i) mask |= support.at(g[i]);
            } else mask = support.at(a) | support.at(b);
            support.push_back(mask);
        }
    }
};

// Charge a paired proof of all but the very last layer. The seed
// costs 18. Keep two full layers, then omit four 183-step digit tests
// per layer. All the depths considered here are at least two.
Wide paired_core(int d) {
    return 18 + 2*830 + 98ULL * ((1ULL << d) - 3);
}

struct Bound : Source {
    int wide = 42;
    // Slot zero identifies the two external weight arguments. Slot h>0
    // identifies the starting position and value at nesting height h.
    using Env = vector<pair<int,int>>;
    map<Env,int> intern{{{},0}};
    vector<Env> envs{{}};
    vector<Mask> uses{0};
    map<array<int,4>,int> assignments;
    map<pair<int,Mask>,int> projections;

    int index(const Env& env) {
        auto [it,fresh] = intern.emplace(env,envs.size());
        if (fresh) {
            Mask mask = 0;
            for (auto p:env) mask |= variable[p.first];
            envs.push_back(env);
            uses.push_back(mask);
        }
        return it->second;
    }

    int enter(int e, int x, int y, int height) {
        auto [it,fresh] = assignments.emplace(array<int,4>{e,x,y,height},0);
        if (fresh) {
            Env key;
            for (auto p:envs[e]) if (p.first!=x && p.first!=y) key.push_back(p);
            key.push_back({x,2*height});
            key.push_back({y,2*height+1});
            sort(key.begin(),key.end());
            it->second = index(key);
        }
        return it->second;
    }

    int restrict_to(int e, Mask s) {
        Mask u = uses[e] & s;
        if (!u) return 0;
        if (u == uses[e]) return e;
        auto [it,fresh] = projections.emplace(make_pair(e,u),0);
        if (fresh) {
            Env key;
            for (auto p:envs[e]) if (variable[p.first] & u) key.push_back(p);
            it->second = index(key);
        }
        return it->second;
    }

    unordered_set<uint64_t> seen;
    vector<pair<int,int>> pending;
    struct Price {
        Wide local = 0;     // ordinary nodes and the outside of the wrappers
        Wide changed = 0;   // core may depend on an external argument
        Wide all = 0;       // all core occurrences in this traversal
    };
    map<array<int,3>,Price> measured;
    set<array<int,9>> independent;
    Wide common = 0;

    void charge(Price& p, int j, int e) {
        auto [op,a,b,h] = nodes[j];
        const auto& g = graphs[a];
        // The clip and final tape use at most 50+830 steps. The remaining
        // tapes have the fixed time, start and value names for this height.
        p.local = add(p.local,880);
        Wide core = paired_core(op=='S'?17:wide);
        p.all = add(p.all,core);
        Mask used = support[b] & ~(support[g[7]] | support[g[8]]);
        for (int i=0; i<4; ++i) used |= support[g[i]];
        int env = restrict_to(e,used);
        for (auto [x,slot]:envs[env]) {
            if (slot<2) {
                p.changed = add(p.changed,core);
                return;
            }
        }
        // Equal keys guarantee the very same identity sequent. Different
        // keys may also agree. Source IDs fix the syntax of all children.
        if (independent.insert({op,g[0],g[1],g[2],g[3],g[7],g[8],sign[a]*b,env}).second)
            common = add(common,core);
    }

    Price cost(int f, int x, int y) {
        auto [it,fresh] = measured.emplace(array<int,3>{f,x,y},Price{});
        if (!fresh) return it->second;
        Price price;
        Wide& n = price.local;
        seen.clear();
        pending.emplace_back(f,x>=0 ? enter(0,x,y,0) : 0);
        while (!pending.empty()) {
            auto [j,e] = pending.back();
            pending.pop_back();
            e = restrict_to(e,support[j]);
            if (!seen.insert((uint64_t(j)<<32) | unsigned(e)).second) continue;
            auto [op,a,b,h] = nodes[j];
            if (op=='|') {
                n = add(n,5);
                pending.emplace_back(a,e);
                pending.emplace_back(b,e);
            } else if (op=='E') {
                n = add(n,2);
                pending.emplace_back(b,e);
            } else if (op=='S' || op=='G') {
                const auto& g = graphs[a];
                charge(price,j,e);
                pending.emplace_back(b,enter(e,name(g[7]),name(g[8]),h));
            } else if (op=='=' || op=='<' || op=='R') ++n;
            else throw runtime_error("expected a formula");
        }
        return it->second = price;
    }

    void report() {
        Wide local=0, transports=0, external=0, fixed=plain;
        int copies[2] = {};
        for (auto [kind,f,x,y,reuse]:requests) {
            Price p = cost(f,x,y);
            if (kind=='i' || kind=='e') {
                local = add(local,product(kind=='i'?2:4,p.local));
                // A body transport may require both signs, in addition to
                // the one identity charged in the common table.
                if (kind=='e') transports = add(transports,product(2,p.all));
            } else {
                int d = kind=='s' ? 17 : wide;
                Wide core = d==17 ? 1738305812ULL :
                            d==39 ? 7290861603811604ULL : 58326892830290196ULL;
                Wide extra = paired_core(d);
                // The seven copies in the matched conclusion all have the
                // same core and at most seven separate outer layers.
                if (!reuse) ++copies[kind=='w'];
                fixed = add(fixed,(reuse ? 0 : core-45)+375+extra+7*880+7);
                local = add(local,product((reuse ? 0 : 45*4)+12*2,p.local));
                // 40 identities, 5 transports (two signs and one
                // identity each) and 12 copies in the conclusion.
                external = add(external,product((reuse ? 0 : 40+5*3)+12,p.changed));
            }
        }
        cout << copies[0] << " short and " << copies[1] << " wide general proofs\n";
        print(fixed); cout << " fixed, "; print(local); cout << " local, ";
        print(common); cout << " common, "; print(transports); cout << " transports, ";
        print(external); cout << " external\n";
        print(add(add(fixed,local),add(common,add(transports,external))));
        cout << " upper bound on primitive inferences with sharing\n";
    }

};

int main(int argc, char** argv) {
    bool shorter = argc==3 && string_view(argv[2])=="--depth39";
    if (argc!=2 && !shorter) return 1;
    ifstream input(argv[1]);
    Bound b;
    if (shorter) b.wide=39;
    b.read(input);
    b.report();
}
