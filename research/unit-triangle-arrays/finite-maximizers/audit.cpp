// Independent verifier. Exhaust by highest occupied color, including repeated-point constraints.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <regex>
#include <sstream>
#include <set>
#include <string>
#include <vector>
using P = std::array<int,2>;
int N,K,D;
long long nodes, extremal_leaves, disconnected;
int norm(P a,P b) {int x=a[0]-b[0],y=a[1]-b[1];return x*x+y*y;}
bool allowed(P a,P b,P c) {
    long long twice=std::abs(a[0]*(b[1]-c[1])+b[0]*(c[1]-a[1])+c[0]*(a[1]-b[1]));
    long long diff=twice-2*N;
    return diff*diff>4*std::max({norm(a,b),norm(b,c),norm(c,a)});
}
std::set<std::vector<P>> forms;
std::vector<P> canonical(const std::vector<P>& fixed) {
    std::vector<P> best;
    for(int swap=0;swap<2;++swap)for(int sx:{-1,1})for(int sy:{-1,1}) {
        std::vector<P> image;
        for(P p:fixed)image.push_back({sx*p[swap],sy*p[1-swap]});
        int xmin=image[0][0],ymin=image[0][1];
        for(P p:image) {xmin=std::min(xmin,p[0]);ymin=std::min(ymin,p[1]);}
        for(P& p:image){p[0]-=xmin;p[1]-=ymin;}
        std::sort(image.begin(),image.end());
        if(best.empty()||image<best)best=image;
    }
    return best;
}
void check(std::vector<P> fixed,const std::vector<P>& pool) {
    ++nodes;
    if(int(fixed.size())>K) {
        for(size_t i=0;i<fixed.size();++i)for(size_t j=0;j<i;++j)for(size_t k=0;k<j;++k) {
            auto a=fixed[i],b=fixed[j],c=fixed[k];
            int det=a[0]*(b[1]-c[1])+b[0]*(c[1]-a[1])+c[0]*(a[1]-b[1]);
            if(abs(det)>2*N){std::cerr<<"large triangle in an extremizer\n";std::exit(1);}
        }
        if(int(fixed.size())!=K+1 || !pool.empty()){
            std::cerr<<"configuration larger than the stated maximum\n";std::exit(1);
        }
        forms.insert(canonical(fixed));
        ++extremal_leaves;
        std::vector<bool> seen(fixed.size(),false);
        std::vector<size_t> frontier={0};seen[0]=true;
        for(size_t i=0;i<frontier.size();++i)for(size_t j=0;j<fixed.size();++j)
            if(!seen[j]&&norm(fixed[frontier[i]],fixed[j])==1){
                seen[j]=true;frontier.push_back(j);
            }
        if(frontier.size()!=fixed.size())++disconnected;
        return;
    }
    if(int(fixed.size()+pool.size())<=K)return;
    auto both=[&](P a,P b) {
        if(norm(a,b)>D)return false;
        for(P c:fixed)if(!allowed(c,a,b))return false;
        return true;
    };
    std::vector<std::vector<P>> parts;
    for(P p:pool) {
        auto it=std::find_if(parts.begin(),parts.end(),[&](const auto& set){
            return std::none_of(set.begin(),set.end(),[&](P q){return both(p,q);});
        });
        if(it==parts.end())parts.push_back({p});else it->push_back(p);
    }
    for(int c=K-int(fixed.size());c<int(parts.size());++c)for(P p:parts[c]) {
        std::vector<P> next;
        for(int j=0;j<c;++j)for(P q:parts[j])if(both(p,q))next.push_back(q);
        fixed.push_back(p);check(fixed,next);fixed.pop_back();
    }
}
int main(int argc,char**argv){
    if(argc!=3&&argc!=4)return 2;
    N=std::stoi(argv[1]); if(N<1||N>100)return 2;
    std::ifstream input(argv[2]); std::string line,record;
    while(std::getline(input,line))if(line.rfind("witness ",0)==0)record=line;
    std::regex form(R"(\((-?[0-9]+),(-?[0-9]+)\))");
    std::vector<P>witness;
    for(std::sregex_iterator i(record.begin(),record.end(),form),end;i!=end;++i)
        witness.push_back({std::stoi((*i)[1]),std::stoi((*i)[2])});
    std::sort(witness.begin(),witness.end()); K=witness.size();
    if(K<1||std::adjacent_find(witness.begin(),witness.end())!=witness.end())return 2;
    for(int i=0;i<K;++i)for(int j=0;j<=i;++j)for(int k=0;k<=j;++k)
        if(!allowed(witness[i],witness[j],witness[k]))return 1;
    // Exhaust all signed directed diameter vectors. Group their D4 orbits canonically.
    std::map<P,int> vectors;
    for(int x=-N;x<=N;++x)for(int y=-N;y<=N;++y)
        if(0<x*x+y*y&&x*x+y*y<N*N)++vectors[{std::max(abs(x),abs(y)),std::min(abs(x),abs(y))}];
    --K; // Branch on every candidate reaching the claimed optimum.

    for(const auto& entry:vectors){
        P o={0,0},b=entry.first;D=norm(o,b);
        
        std::vector<P> pool;
        // Reverse y ordering so that the color partitions and recursive trees differ.
        for(int x=-N;x<=N;++x)for(int y=N;y>=-N;--y){
            P p={x,y};if(p!=o&&p!=b&&norm(o,p)<=D&&norm(b,p)<=D&&allowed(o,b,p))pool.push_back(p);
        }
        check({o,b},pool);
    }
    if(argc==4) {
        std::ofstream out(argv[3]);if(!out)return 2;
        for(const auto& form:forms) {
            for(P v:form)out<<"("<<v[0]<<","<<v[1]<<") ";
            out<<"\n";
        }
    }
    std::cout<<N<<" "<<(K+1)<<" "<<vectors.size()<<" "<<nodes<<" "<<extremal_leaves<<" "<<disconnected<<" "<<forms.size()<<" all-extremizers-small\n";
}
