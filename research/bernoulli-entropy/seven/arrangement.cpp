// Enumerate equality patterns of subset sums using exact row spaces of the tie equations.
// Strictly positive successive gaps encode the strictly increasing distinct weights.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>

#ifdef NDEBUG
#error "The six-bit certificate requires runtime arithmetic assertions."
#endif
std::uint64_t max_elimination=0,max_denominator=0,max_signature=0;
constexpr int Max=6;
using Row=std::array<long long,Max>;
struct Space {
    std::array<Row,Max> a{};
    int rank=0;
    bool operator==(const Space& t) const{return a==t.a;}
};
struct Hash {
    size_t operator()(const Space& s) const {
        size_t h=0xcbf29ce484222325ULL;
        for(int i=0;i<s.rank;++i)for(auto x:s.a[i])h=(h^size_t(x))*0x100000001b3ULL;
        return h;
    }
};
int k,n;
int pivot(const Row& r){for(int i=0;i<k;++i)if(r[i])return i;return k;}
void primitive(Row& r){
    long long g=0;
    for(int i=0;i<k;++i)g=std::gcd(g,r[i]);
    if(!g)return;
    if(r[pivot(r)]<0)g=-g;
    for(int i=0;i<k;++i)r[i]/=g;
}
void eliminate(Row& dst,const Row& src,int p){
    if(!dst[p])return;
    long long t=dst[p],u=src[p];
    for(int j=0;j<k;++j){
        __int128 z=(__int128)dst[j]*u-(__int128)src[j]*t;
        assert(z>-(static_cast<__int128>(1)<<62) && z<(static_cast<__int128>(1)<<62));
        max_elimination=std::max(max_elimination,std::uint64_t(z<0 ? -z:z));
        dst[j]=(long long)z;
    }
    primitive(dst);
}
Space extend(const Space& s,Row r){
    for(int i=0;i<s.rank;++i)eliminate(r,s.a[i],pivot(s.a[i]));
    primitive(r);
    int j=pivot(r);
    if(j==k)return s;
    Space t=s;
    for(int i=0;i<t.rank;++i)eliminate(t.a[i],r,j);
    t.a[t.rank++]=r;
    std::sort(t.a.begin(),t.a.begin()+t.rank,[](const Row& x,const Row& y){return pivot(x)<pivot(y);});
    return t;
}
bool positive_kernel(const Space& s){
    if(s.rank==k)return false;
    for(int i=0;i<s.rank;++i){
        bool mixed=false;
        for(int j=0;j<k;++j)mixed |= s.a[i][j]<0;
        if(!mixed)return false;
    }
    int covered=0,full=(1<<k)-1;
    for(int zero=0;zero<=full;++zero){
        if(__builtin_popcount((unsigned)zero)!=k-1-s.rank)continue;
        Space t=s;
        for(int j=0;j<k;++j)if(zero&(1<<j)){
            Row e{}; e[j]=1;t=extend(t,e);
        }
        if(t.rank!=k-1)continue;
        int pivots=0;
        for(int i=0;i<t.rank;++i)pivots|=1<<pivot(t.a[i]);
        int f=__builtin_ctz((unsigned)(full^pivots)), support=1<<f;
        bool good=true;
        for(int i=0;i<t.rank;++i){
            if(t.a[i][f]>0){good=false;break;}
            if(t.a[i][f]<0)support|=1<<pivot(t.a[i]);
        }
        if(good)covered|=support;
        if(covered==full)return true;
    }
    return false;
}
std::set<std::vector<unsigned long long>> laws;
unsigned long long valid=0;
void handle(const std::vector<int>& multiplicity){
    k=multiplicity.size();
    std::vector<Row> sums(1<<n);
    std::vector<int> group;
    for(int g=0;g<k;++g)for(int i=0;i<multiplicity[g];++i)group.push_back(g);
    for(int mask=0;mask<1<<n;++mask)for(int i=0;i<n;++i)if(mask&(1<<i))
        for(int j=0;j<=group[i];++j)++sums[mask][j];
    std::set<Row> arrangement;
    for(auto x:sums)for(auto y:sums){
        Row h{};for(int j=0;j<k;++j)h[j]=x[j]-y[j];
        primitive(h);
        if(*std::min_element(h.begin(),h.end())<0)arrangement.insert(h);
    }
    std::unordered_set<Space,Hash> seen;
    std::vector<Space> queue(1);
    seen.insert(Space{});
    for(size_t at=0;at<queue.size();++at){
        Space s=queue[at];
        ++valid;
        // Each free variable gives one rational kernel-basis vector. Multiplying
        // by the common denominator produces integral separating signatures.
        long long den=1;
        for(int i=0;i<s.rank;++i) {
            const long long p=s.a[i][pivot(s.a[i])];
            assert(den>0 && p>0);
            __int128 next=(__int128)(den/std::gcd(den,p))*p;
            assert(0<next && next<=INT64_MAX);
            den=(long long)next;
        }
        max_denominator=std::max(max_denominator,std::uint64_t(den));
        std::map<Row,unsigned long long> bins;
        for(int mask=0;mask<1<<n;++mask){
            Row column{};
            for(int j=0;j<k;++j){
                __int128 sum=(__int128)den*sums[mask][j];
                for(int i=0;i<s.rank;++i){
                    int p=pivot(s.a[i]);
                    sum-=(__int128)sums[mask][p]*s.a[i][j]*(den/s.a[i][p]);
                }
                assert(sum>=INT64_MIN && sum<=INT64_MAX);
                max_signature=std::max(max_signature,std::uint64_t(sum<0 ? -sum:sum));
                column[j]=(long long)sum;
            }
            bins[column]+=1ULL<<(5*__builtin_popcount((unsigned)mask));
        }
        std::vector<unsigned long long> law;
        for(auto& b:bins)law.push_back(b.second);
        std::sort(law.begin(),law.end());
        if(laws.insert(law).second){
            for(auto m:multiplicity)std::cout<<m<<" ";
            std::cout<<"|";
            for(int i=0;i<s.rank;++i)for(int j=0;j<k;++j)std::cout<<" "<<s.a[i][j];
            std::cout<<" |";
            for(auto z:law)std::cout<<" "<<z;
            std::cout<<"\n";
        }
        if(s.rank>=k-1)continue;
        for(const Row& h:arrangement){
            Space t=extend(s,h);
            if(t.rank>s.rank && seen.insert(t).second && positive_kernel(t))queue.push_back(t);
        }
    }
}
int main(int argc,char** argv){
    n=argc==2 ? std::atoi(argv[1]):6;
    if(n<1 || n>Max)return 2;
    for(int cuts=0;cuts<(1<<(n-1));++cuts){
        std::vector<int> comp(1,1);
        for(int j=0;j<n-1;++j)if(cuts&(1<<j))comp.push_back(1);else ++comp.back();
        handle(comp);
    }
    std::cerr<<"bits "<<n<<" feasible flats "<<valid<<" entropy laws "<<laws.size()
             <<" max_abs_elimination "<<max_elimination<<" max_denominator "<<max_denominator
             <<" max_abs_signature "<<max_signature<<"\n";
}
