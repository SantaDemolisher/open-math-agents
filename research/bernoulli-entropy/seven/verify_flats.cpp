// Independent finite arrangement checker: positive kernels are represented by
// primitive nonnegative extreme rays. Hyperplane intersection uses opposite-
// sign ray combinations, with no row reduction or LP feasibility tests.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>

#ifdef NDEBUG
#error "The six-bit certificate requires runtime arithmetic assertions."
#endif
std::uint64_t max_ray_sum=0,max_weight=0,max_subset_sum=0,max_dot=0;
constexpr int M=6;
using Ray=std::array<int,M>;
using Cone=std::vector<Ray>;
using Law=std::vector<unsigned long long>;
int n,k;
int support(const Ray& x) {int s=0;for(int i=0;i<k;++i)if(x[i])s|=1<<i;return s;}
Ray primitive(Ray x) {
    int g=0;for(int i=0;i<k;++i)g=std::gcd(g,x[i]);
    if(g)for(int i=0;i<k;++i)x[i]/=g;
    return x;
}
long long dot(const Ray& r,const Ray& h) {
    __int128 z=0;for(int i=0;i<k;++i)z+=(__int128)r[i]*h[i];
    assert(z>-INT64_MAX && z<INT64_MAX);
    max_dot=std::max(max_dot,std::uint64_t(z<0 ? -z:z));
    return (long long)z;
}
struct Hash {
    size_t operator()(const Cone& c) const {
        size_t h=1;
        for(auto& r:c)for(auto x:r)h=(h^(std::uint64_t(unsigned(x))+1ULL))*0x100000001b3ULL;
        return h;
    }
};
bool slice(const Cone& c,const Ray& h,Cone& out) {
    std::vector<std::pair<int,long long>> plus,minus;
    Cone candidates;
    for(size_t i=0;i<c.size();++i) {
        auto z=dot(c[i],h);
        if(z>0)plus.emplace_back(int(i),z);
        else if(z<0)minus.emplace_back(int(i),-z);
        else candidates.push_back(c[i]);
    }
    if(plus.empty() || minus.empty())return false;
    for(auto [p,a]:plus)for(auto [m,b]:minus){
        long long g=std::gcd(a,b);
        Ray r{};
        for(int j=0;j<k;++j) {
            __int128 z=(__int128)c[p][j]*(b/g)+(__int128)c[m][j]*(a/g);
            assert(z>=0 && z<=std::numeric_limits<int>::max());r[j]=int(z);
            max_ray_sum=std::max(max_ray_sum,std::uint64_t(z));
        }
        candidates.push_back(primitive(r));
    }
    std::sort(candidates.begin(),candidates.end());
    candidates.erase(std::unique(candidates.begin(),candidates.end()),candidates.end());
    std::vector<int> masks;
    for(auto& r:candidates)masks.push_back(support(r));
    int covered=0;
    for(size_t i=0;i<candidates.size();++i){
        int s=masks[i];
        if(std::any_of(masks.begin(),masks.end(),[&](int j){return j!=s && (j&s)==j;}))continue;
        for(auto& r:out)assert(support(r)!=s);
        out.push_back(candidates[i]);covered|=s;
    }
    assert(covered==(1<<k)-1);
    return true;
}
std::set<Law> all_laws;
std::uint64_t total_cones=0;
void run(const std::vector<int>& mult) {
    k=mult.size();
    std::set<Ray> equations;
    Ray diff{};
    auto differences=[&](auto& f,int i)->void {
        if(i<k){
            for(int z=-mult[i];z<=mult[i];++z){diff[i]=z;f(f,i+1);}
            return;
        }
        Ray h{};int suffix=0;
        for(int j=k-1;j>=0;--j){suffix+=diff[j];h[j]=suffix;}
        if(*std::min_element(h.begin(),h.end())>=0 || *std::max_element(h.begin(),h.end())<=0)return;
        h=primitive(h);for(auto z:h)if(z){if(z<0)for(auto& a:h)a=-a;break;}
        equations.insert(h);
    };
    differences(differences,0);
    Cone initial;
    for(int j=0;j<k;++j){Ray e{};e[j]=1;initial.push_back(e);}
    std::sort(initial.begin(),initial.end());
    std::vector<Cone> queue{initial};
    std::unordered_set<Cone,Hash> seen{initial};
    for(size_t i=0;i<queue.size();++i){
        Cone c=queue[i];++total_cones;
        std::map<std::vector<int>,unsigned long long> bins;
        std::vector<std::vector<int>> unit;
        for(int g=0;g<k;++g){
            std::vector<int> w;
            for(auto& r:c){
                long long z=std::accumulate(r.begin(),r.begin()+g+1,0LL);
                assert(0<=z && z<=std::numeric_limits<int>::max());
                w.push_back(int(z));max_weight=std::max(max_weight,std::uint64_t(z));
            }
            for(int j=0;j<mult[g];++j)unit.push_back(w);
        }
        for(int s=0;s<1<<n;++s){
            std::vector<int> v(c.size());
            for(int j=0;j<n;++j)if(s&(1<<j))for(size_t t=0;t<c.size();++t){
                long long z=(long long)v[t]+unit[j][t];
                assert(0<=z && z<=std::numeric_limits<int>::max());
                v[t]=int(z);max_subset_sum=std::max(max_subset_sum,std::uint64_t(z));
            }
            bins[v]+=1ULL<<(5*__builtin_popcount((unsigned)s));
        }
        Law law;for(const auto& b:bins)law.push_back(b.second);
        std::sort(law.begin(),law.end());all_laws.insert(law);
        if(c.size()==1)continue;
        for(const Ray& h:equations){
            Cone next;
            if(slice(c,h,next) && seen.insert(next).second)queue.push_back(std::move(next));
        }
    }
}
int main(int argc,char** argv) {
    n=argc==2 ? std::atoi(argv[1]):6;
    if(n<1 || n>M)return 2;
    std::vector<int> comp;
    auto compositions=[&](auto& f,int remain)->void {
        if(!remain){run(comp);return;}
        for(int i=1;i<=remain;++i){comp.push_back(i);f(f,remain-i);comp.pop_back();}
    };
    compositions(compositions,n);
    for(auto& law:all_laws){for(auto x:law)std::cout<<x<<" ";std::cout<<"\n";}
    std::cerr<<"bits "<<n<<" feasible cones "<<total_cones<<" entropy laws "<<all_laws.size()
             <<" max_preprimitive_ray "<<max_ray_sum<<" max_weight "<<max_weight
             <<" max_subset_sum "<<max_subset_sum<<" max_abs_dot "<<max_dot<<"\n";
}
