// Candidate signed stabilizer subgroups for seven-copy universal CCZ concentration.
// C++17. Integer Gaussian numerators throughout.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <tuple>
#include <cstdint>
#include <string>
// A group is a sorted list of signed Hermitian labels. The x mask is
// least significant. Bit 14 is the sign. Products use i^w X^x Z^z,
// w = popcount(x & z) + 2 sign. All product calls are on commuting pairs.
#ifdef NDEBUG
#error "Assertions required"
#endif
using namespace std;
constexpr int N=7, D=1<<N, M=D-1, MASK=D*D-1, NEG=D*D;
using G=vector<int>;
int x(int v){return v&M;}
int z(int v){return (v>>N)&M;}
int wt(int v){return __builtin_popcount((unsigned)v);}
int sym(int a,int b){return wt((x(a)&z(b))^(x(b)&z(a)))&1;}
int phase(int v){return (wt(x(v)&z(v))+2*int((v&NEG)!=0))&3;}
// i^phase X^x Z^z
int mul(int a,int b){
    int t=(a^b)&MASK;
    int r=(phase(a)+phase(b)+2*wt(z(a)&x(b))+4-phase(t))&3;
    assert(!(r&1));
    return t+(r==2?NEG:0);
}
G extend(const G& H,int u){
    G v=H;
    for(int a:H)v.push_back(mul(a,u));
    return v;
}
int lowest(const G& H,int u){
    int a=u;
    for(int b:H)a=min(a,u^(b&MASK));
    return a;
}
G lines(const G& H){
    G out;
    for(int u=1;u<=MASK;++u){
        if(lowest(H,u)!=u)continue;
        bool good=true;
        for(int b:H)if(sym(u,b)){good=false;break;}
        if(good)out.push_back(u);
    }
    return out;
}
struct C{
    int a=0,b=0;
    C rot(int k) const{
        switch(k&3){case 0:return *this; case 1:return {-b,a};case 2:return {-a,-b};default:return {b,-a};}
    }
    int norm()const{return a*a+b*b;}
    C operator*(C y)const{return {a*y.a-b*y.b,a*y.b+b*y.a};}
    C star()const{return {a,-b};}
    void operator+=(C y){a+=y.a;b+=y.b;}
};
struct Hm {
    int a=0,d=0,r=0,i=0;
    bool operator<(const Hm& u)const{return tie(a,d,r,i)<tie(u.a,u.d,u.r,u.i);}
    bool operator==(const Hm& u)const{return tie(a,d,r,i)==tie(u.a,u.d,u.r,u.i);}
    Hm operator+(const Hm& y)const{return {a+y.a,d+y.d,r+y.r,i+y.i};}
    bool dom(const Hm& y)const{return a>=y.a && d>=y.d && (a-y.a)*(d-y.d)>=(r-y.r)*(r-y.r)+(i-y.i)*(i-y.i);}
};
ostream& operator<<(ostream& s,const Hm& v){return s<<v.a<<" "<<v.d<<" "<<v.r<<" "<<v.i;}
ostream& operator<<(ostream& s,const G& h){for(int j=0;j<int(h.size());++j)s<<(j?".":"")<<h[j];return s;}
using Vec=array<C,D>;
array<G,3> words;
array<Hm,2*NEG> contributions;
array<array<int,D>,5040> permuted;
void init(){
    for(int i=0;i<D;++i)if(wt(i)<=2)words[wt(i)].push_back(i);
    for(int p=0;p<2*NEG;++p){
        C a{},d{},r{};
        for(int t:words[1])if(wt(t^x(p))==1)a+=C{1,0}.rot(phase(p)+2*wt(t&z(p)));
        for(int t:words[2]){
            int j=wt(t^x(p));
            auto u=C{1,0}.rot(phase(p)+2*wt(t&z(p)));
            if(j==1)r+=u;
            if(j==2)d+=u;
        }
        assert(a.b==0 && d.b==0);
        contributions[p]={a.a,d.a,r.a,r.b};
    }
    array<int,N> a{0,1,2,3,4,5,6};
    int count=0;
    do{
        for(int v=0;v<D;++v){
            int w=0;
            for(int j=0;j<N;++j)w|=((v>>j)&1)<<a[j];
            permuted[count][v]=w;
        }
        ++count;
    }while(next_permutation(a.begin(),a.end()));
    assert(count==5040);
}
G canon(const G& H){
    G best=H,g(H.size());
    sort(best.begin(),best.end());
    for(auto& m:permuted){
        for(int i=0;i<int(H.size());++i){
            int v=H[i];
            g[i]=m[x(v)]|(m[z(v)]<<N)|(v&NEG);
        }
        sort(g.begin(),g.end());
        if(g<best)best=g;
    }
    return best;
}
Vec projected(const G& H,int w){
    Vec u{};
    for(int v:H)for(int j:words[w])
        u[j^x(v)]+=C{1,0}.rot(phase(v)+2*wt(j&z(v)));
    return u;
}
bool spectrum(const G& H,int w){
    auto a=projected(H,w);
    int norm=0;
    G support;
    for(int i=0;i<D;++i)if(a[i].norm()){norm+=a[i].norm();support.push_back(i);}
    assert(norm>0);
    int hits=0;
    for(int v:lines(H)){
        C b{};
        for(int j:support)
            b+=a[j^x(v)].star()*a[j].rot(phase(v)+2*wt(j&z(v)));
        assert(b.b==0);
        if(!b.a)continue;
        if(2*abs(b.a)!=norm)return false;
        ++hits;
    }
    return hits==28;
}
map<G,Hm> leaves;
set<G> raw;
long long tested=0,rk1=0,nonzero=0,passed=0;
void examine(G H){
    tested++;
    Hm s{};
    for(int h:H)s=s+contributions[h];
    assert(s.a>=0 && s.d>=0 && s.a*s.d>=s.r*s.r+s.i*s.i);
    if(s.a+s.d==0)return;
    ++nonzero;
    if(s.a*s.d!=s.r*s.r+s.i*s.i)return;
    ++rk1;
    sort(H.begin(),H.end());
    if(raw.count(H))return;
    raw.insert(H);
    if(!spectrum(H,(s.a?1:2)))return;
    ++passed;
    auto k=canon(H);
    assert(!leaves.count(k)||leaves.at(k)==s);
    leaves[k]=s;
}
int triples[4]={};
// Enumerate Venn multiplicities through sorted triples of local bits.
// Signed rank-two cores use an entire quotient plane, ordered by the
// three least representatives u < v < u+v. Rank-three cores need a line.
void covers(int idx,int low,int a,int b,int c){
    if(idx<N){
        for(int t=low;t<8;++t)
            covers(idx+1,t,a|((t&1)<<idx),b|(((t>>1)&1)<<idx),c|(((t>>2)&1)<<idx));
        return;
    }
    if(!a||!b||!c||((wt(a)|wt(b)|wt(c)|wt(a&b)|wt(a&c)|wt(b&c))&1))return;
    G H=extend(extend({0},a|NEG),(b<<N)|NEG);
    int y=c|(c<<N)|NEG;
    if(a==b && b==c){
        if(H[3]!=y)return;
        ++triples[2];
        auto V=lines(H);
        assert(V.size()==1023);
        for(int u:V)for(int v:V)if(u<v && v<lowest(H,u^v) && !sym(u,v))
            for(int s=0;s<2;++s)for(int t=0;t<2;++t)
                examine(extend(extend(H,u+s*NEG),v+t*NEG));
    }else{
        ++triples[3];
        H=extend(H,y);
        auto V=lines(H);
        assert(V.size()==255);
        for(int u:V)for(int s=0;s<2;++s)examine(extend(H,u+s*NEG));
    }
}

using Front=set<Hm>;
G ordered(const G& H) {
    G sigma={0};
    for(auto v:H)if(find(sigma.begin(),sigma.end(),v)==sigma.end())sigma=extend(sigma,v);
    G check=sigma;
    sort(check.begin(),check.end());
    assert(check==H);
    return sigma;
}
struct Link{
    G pos,neg;
};
// The parent of a signed code is a hyperplane. Twisting the remaining
// coset by a minus sign produces the other outcome for that hyperplane.
// Only common permutations of input qubits are quotiented out.
void solve(){
    map<G,Front> L;
    for(auto& rec:leaves)L[rec.first]={rec.second};
    for(int r=4;r>0;--r){
        map<G,vector<Link>> moves;
        for(auto& rec:L){
            auto H=ordered(rec.first);
            for(int j=1;j<(1<<r);++j){
                G sub,opposite;
                for(int mask=0;mask<(1<<r);++mask){
                    int w=H[mask];
                    if(wt(mask&j)%2){
                        opposite.push_back(w^NEG);
                    }else{
                        sub.push_back(w);
                        opposite.push_back(w);
                    }
                }
                moves[canon(sub)].push_back({rec.first,canon(opposite)});
            }
        }
        map<G,Front> result;
        size_t dominated=0,total=0;
        for(auto& record:moves){
            Front possible;
            for(auto& mv:record.second){
                const Front& pos=L.at(mv.pos);
                if(L.count(mv.neg)){
                    const Front& neg=L.at(mv.neg);
                    for(auto a:pos)for(auto b:neg)possible.insert(a+b);
                }else possible.insert(pos.begin(),pos.end());
            }
            for(auto a:possible){
                bool small=false;
                for(auto b:possible)if(!(a==b)&&b.dom(a)){small=true;break;}
                if(!small){
                    result[record.first].insert(a);
                    cout<<r-1<<" "<<record.first<<" "<<a<<"\n";
                }else ++dominated;
            }
            total+=possible.size();
        }
        cerr<<"rank "<<r-1<<" classes "<<moves.size()<<" matrices "<<total<<" dominated "<<dominated<<" left "<<total-dominated<<"\n";
        L.swap(result);
    }
    assert(L.at(G{0}).size()==1);
    assert(((*L.at(G{0}).begin())==Hm{48,48,0,0}));
    for(auto m:L.at(G{0}))cerr<<"root "<<m<<"\n";
}


int main(){
    init(); covers(0,0,0,0,0);
    cerr<<"triples "<<triples[2]<<" "<<triples[3]<<", tests "<<tested<<", nonzero "<<nonzero<<", rank one "<<rk1<<", distinct rank one "<<raw.size()<<", spectrum "<<passed<<", classes "<<leaves.size()<<"\n";
    map<Hm,int> hist;
    for(auto&a:leaves){hist[a.second]++;cout<<4<<" "<<a.first<<" "<<a.second<<"\n";}
    solve(); for(auto a:hist)cerr<<a.first<<" : "<<a.second<<"\n";
}

