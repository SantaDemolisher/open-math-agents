// Exact outward-rounded Hessian bounds for seven-bit Bernstein mass cells.
// Logarithms are supplied as certified grid enclosures, generated independently
// with the rational atanh series. The program requires assertions and 128-bit integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "All interval and arithmetic assertions must remain active."
#endif

using I=__int128_t;
using U64=std::uint64_t;
constexpr I unit=I(1)<<54;
constexpr int N=7,grid=4096;
struct Box { I lo,hi; };
I absolute(I a){return a<0 ? -a:a;}
I floorunit(I x){return x>=0 ? x/unit:-((-x+unit-1)/unit);}
I ceilunit(I x){return -floorunit(-x);}
Box add(Box a,Box b){return {a.lo+b.lo,a.hi+b.hi};}
Box scale(Box a,I k){return k>=0 ? Box{k*a.lo,k*a.hi}:Box{k*a.hi,k*a.lo};}
Box times(Box a,Box b){
    // In the only large product, the first factor is a second derivative
    // and the second a negative logarithm. Check every product before evaluating.
    I aa=std::max(absolute(a.lo),absolute(a.hi));
    I bb=std::max(absolute(b.lo),absolute(b.hi));
    assert(!aa || bb<=std::numeric_limits<I>::max()/aa);
    std::array<I,4> p={a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
    return {floorunit(*std::min_element(p.begin(),p.end())),
            ceilunit(*std::max_element(p.begin(),p.end()))};
}
std::string decimal(I x){
    if(x<0)return "-"+decimal(-x);
    std::string s;
    do{s.push_back(char('0'+x%10));x/=10;}while(x);
    std::reverse(s.begin(),s.end());return s;
}
std::array<Box,grid+1> logs;
Box logpoint(I x){
    assert(x>0 && x<=unit);
    int b=63-__builtin_clzll((U64)x);
    int j=int((x*grid)>>b);
    assert(grid<=j && j<2*grid);
    Box mant={logs[j-grid].lo,logs[j+1-grid].hi};
    return add(mant,scale(logs[grid],b-54));
}
struct Basis {Box p,d,dd;};
struct Law {std::vector<std::pair<int,int>> cells;};
std::vector<U64> fields;
struct Node {
    I left,right;
    std::array<Basis,8> cells;
    std::vector<I> upper;
    Node(I l,I r):left(l),right(r),upper(fields.size(),std::numeric_limits<I>::max()){
        Box p={l,r},q={unit-r,unit-l};
        std::array<Box,8> pp,qq;
        pp[0]=qq[0]={unit,unit};
        for(int i=1;i<=N;++i){pp[i]=times(pp[i-1],p);qq[i]=times(qq[i-1],q);}
        auto t=[&](int i,int j){return times(pp[i],qq[j]);};
        for(int i=0;i<=N;++i){
            int j=N-i; Box d{0,0},dd{0,0};
            if(i)d=add(d,scale(t(i-1,j),i));
            if(j)d=add(d,scale(t(i,j-1),-j));
            if(i>=2)dd=add(dd,scale(t(i-2,j),i*(i-1)));
            if(j>=2)dd=add(dd,scale(t(i,j-2),j*(j-1)));
            if(i*j)dd=add(dd,scale(t(i-1,j-1),-2*i*j));
            cells[i]={t(i,j),d,dd};
        }
    }
    I contribution(int id){
        I& val=upper[id];
        if(val!=std::numeric_limits<I>::max())return val;
        U64 c=fields[id]; Box p{0,0},d{0,0},dd{0,0};int count=0;
        for(int i=0;i<=N;++i,c>>=6){
            int z=c&63;count+=z;
            p=add(p,scale(cells[i].p,z));d=add(d,scale(cells[i].d,z));
            dd=add(dd,scale(cells[i].dd,z));
        }
        assert(c==0 && count>=1 && count<=128 && p.hi>0);
        I lo=p.lo>0 ? logpoint(std::min(unit,p.lo)).lo:7*logpoint(left).lo;
        I hi=logpoint(std::min(unit,p.hi)).hi;
        assert(lo<=hi && lo>=-64*unit && hi<=unit/128);
        I floor_d=std::max(I(0),std::max(d.lo,-d.hi));
        // Every bin has Bernstein coefficients in [0,1] after normalization
        // by choose(7,k), hence |m'|<=7 on [0,1]. This bound also holds for
        // a lower bound on |m'| extracted from any enclosing derivative interval.
        assert(floor_d<=7*unit);
        I fisher=(floor_d*floor_d)/p.hi;
        val=times(dd,{-hi,-lo}).hi-fisher;
        // The sum over at most 128 bins then fits comfortably in signed I.
        assert(absolute(val)<(I(1)<<100));
        return val;
    }
};
std::map<U64,Node> nodes;
std::uint64_t leaves=0,visited=0;
I worst=std::numeric_limits<I>::min();
void certify(const Law& law,U64 id,I l,I r){
    ++visited;
    auto it=nodes.find(id);
    if(it==nodes.end())it=nodes.try_emplace(id,l,r).first;
    Node& node=it->second;
    assert(node.left==l && node.right==r);
    I sum=0;
    for(auto [cell,frequency]:law.cells)sum+=frequency*node.contribution(cell);
    if(sum<0){++leaves;worst=std::max(worst,sum);return;}
    I m=(l+r)/2;
    assert(l<m && m<r && id<(U64(1)<<62));
    certify(law,2*id,l,m);certify(law,2*id+1,m,r);
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    std::ifstream table(argv[1]),input(argv[2]);assert(table&&input);
    for(int i=0;i<=grid;++i){int j;long long a,b;assert(table>>j>>a>>b);assert(j==i+grid && a<=b);logs[i]={a,b};}
    int choose[]={1,7,21,35,35,21,7,1};
    std::vector<Law> laws;std::map<U64,int> index;
    std::string line;
    while(std::getline(input,line)){
        auto pos=line.rfind('|');assert(pos!=std::string::npos);
        std::istringstream ss(line.substr(pos+1));U64 c;std::map<int,int> freq;
        std::array<int,8> totals{};
        while(ss>>c){
            auto [it,newentry]=index.emplace(c,(int)fields.size());
            if(newentry)fields.push_back(c);
            ++freq[it->second];
            assert((c>>48)==0);
            for(int i=0;i<=7;++i)totals[i]+=int((c>>(6*i))&63);
        }
        assert(std::equal(totals.begin(),totals.end(),choose));
        laws.push_back({{freq.begin(),freq.end()}});
    }
    assert(!laws.empty());
    auto start=std::chrono::steady_clock::now();
    for(auto& law:laws)certify(law,1,unit/1024,unit/2);
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"{\"laws\":"<<laws.size()<<",\"unique_cells\":"<<fields.size()
             <<",\"leaves\":"<<leaves<<",\"visited\":"<<visited<<",\"distinct_intervals\":"<<nodes.size()
             <<",\"maximum_upper_numerator\":"<<decimal(worst)<<",\"scale\":"<<decimal(unit)
             <<",\"seconds\":"<<seconds<<"}\n";
}
