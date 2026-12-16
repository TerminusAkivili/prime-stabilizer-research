// Build an unoptimized outcome graph from the manuscript's Weyl routines.
// Every choice is kept. Quotient only by identical continuation diagrams.
#include "character.inc"
#include <set>
#include <sstream>

using namespace std;
using Ends=array<int,3>; // unscaled terminal masses by target
map<Ends,int> leafIds;
map<vector<int>,int> splitIds, choiceIds;
int nNodes=0;
int leaf(Ends p) {
    auto [i,fresh]=leafIds.emplace(p,nNodes);
    if(fresh){ cout<<"L "<<nNodes++<<" "<<3*p[0]<<" "<<3*p[1]<<" "<<3*p[2]<<"\n"; }
    return i->second;
}
int node(char type,vector<int> kids){
    sort(kids.begin(),kids.end());
    if(type=='C') kids.erase(unique(kids.begin(),kids.end()),kids.end());
    if(kids.size()==1) return kids.front();
    auto& ids=(type=='C'?choiceIds:splitIds);
    auto [i,fresh]=ids.emplace(kids,nNodes);
    if(fresh){
        cout<<type<<" "<<nNodes++;
        for(int k:kids)cout<<" "<<k;
        cout<<"\n";
    }
    return i->second;
}
void enumerateGame(int n,int id,const vector<string>& prefix,const Wave& seedInput){
    vector<Wave> s={seedInput};
    for(const string& d:prefix){
        Plan op=make_plan(d);
        vector<Wave> next;
        for(auto& t:s)for(int b=0;b<3;b++) next.push_back(child(t,op,b));
        s.swap(next);
    }
    vector<Ends> totals(first.size()*tail.size());
    vector<int> adaptive;
    const int omit=leaf({0,0,0});
    for(auto& w:s){
        if(!w[0].a){adaptive.push_back(omit);continue;}
        vector<int> menu;
        for(size_t i=0;i<first.size();++i){
            vector<int> outcomes;
            for(int b=0;b<3;b++){
                auto h=child(w,first[i],b);
                if(!h[0].a){outcomes.push_back(omit);continue;}
                int ids[40];size_t used=0;
                for(size_t j=0;j<tail.size();++j){
                    const auto a=final_mass(h.data(),tail[j]).a;
                    assert(a[2]==a[3]+a[4] && a[0]==a[1]+a[2]);
                    Ends e{a[1],a[3],a[4]};
                    int k=a[0]?leaf(e):omit;
                    if(find(ids,ids+used,k)==ids+used)ids[used++]=k;
                    auto& dest=totals[i*tail.size()+j];
                    for(int p=0;p<3;p++)dest[p]+=e[p];
                }
                outcomes.push_back(node('C',vector<int>(ids,ids+used)));
            }
            menu.push_back(node('S',outcomes));
        }
        adaptive.push_back(node('C',menu));
    }
    set<Ends> fs(totals.begin(),totals.end());
    vector<int> fixed;
    for(auto e:fs)fixed.push_back(leaf(e));
    int fid=node('C',fixed);
    cout<<"P "<<n<<" "<<id<<" "<<fid;
    for(int t:adaptive)cout<<" "<<t;
    cout<<"\n";
}
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    map<int,Wave> seedInputs;
    for(int n=3;n<=6;n++)seedInputs[n]=seed(n);
    int n,id;
    while(cin>>n>>id){
        vector<string> ds(n-3);for(auto& d:ds)cin>>d;
        enumerateGame(n,id,ds,seedInputs[n]);
    }
    cerr<<nNodes<<" nodes. Leaves "<<leafIds.size()<<", splits "<<splitIds.size()<<", menus "<<choiceIds.size()<<"\n";
    return 0;
}
