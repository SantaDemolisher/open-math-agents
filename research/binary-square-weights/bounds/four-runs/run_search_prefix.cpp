// Exhaust all positive run widths summing to k and all relevant inter-run gaps.
// Each output row lists the widths, then the start exponents (omitting zero).
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>
using Word=std::uint64_t;
constexpr int num_limbs=60;
using Limbs=std::array<Word,num_limbs>;
int runs,k,cap,vertex_cap,H;
std::array<int,14> width{},start{};
std::array<Word,14> mask{};
std::uint64_t checked=0,hits=0,nodes=0,shapes=0;
void add(Limbs& v,Word x,int e) {
    int i=e/64;
    const int r=e%64;
    const Word before=v[i],low=x<<r;
    v[i]+=low;
    Word carry=(r ? x>>(64-r):0)+(v[i]<before);
    while(carry){
        ++i;assert(i<num_limbs);
        const Word old=v[i];v[i]+=carry;carry=v[i]<old;
    }
}
// The kth low set bit limits the next start: at least one higher bit remains.
int next_limit(const Limbs& v,int used,int bound){
    int want=k-width[runs-1]+1;
    for(int i=0;i<used;++i){
        const int amount=__builtin_popcountll(v[i]);
        if(amount>=want){
            Word z=v[i];
            while(--want>0) z&=z-1;
            return std::min(bound,64*i+__builtin_ctzll(z)-1);
        }
        want-=amount;
    }
    return bound;
}
void solve(int index,const Limbs& square){
    ++nodes;
    int room=0;
    for(int i=index;i+1<runs;++i)room+=width[i]+1;
    const int floor=start[index-1]+width[index-1]+1;
    const int used=(2*(start[index-1]+width[index-1])+63)/64;
    int limit=next_limit(square,used,cap-room);
    if(index+1==runs) {
        const int xlen=start[index-1]+width[index-1];
        limit=std::min(limit,std::max(2*xlen,xlen+width[index]+1));
    }
    for(int h=floor;h<=limit;++h){
        start[index]=h;
        Limbs full=square;
        for(int j=0;j<index;++j)add(full,2*mask[index]*mask[j],h+start[j]);
        add(full,mask[index]*mask[index],2*h);
        if(index+1<runs){solve(index+1,full);continue;}
        ++checked;
        int weight=0;
        const int limbs=(2*(h+width[index])+63)/64;
        for(int i=0;i<limbs && weight<=k;++i)weight+=__builtin_popcountll(full[i]);
        if(weight!=k)continue;
        const int xlen=start[index-1]+width[index-1];
        if(h>=std::max(2*xlen,xlen+width[index]+1)){std::cerr<<"Infinite stable tail found\n";std::exit(3);}
        ++hits;
        for(int i=0;i<runs;++i)std::cout<<width[i]<<' ';
        for(int i=1;i<runs;++i)std::cout<<start[i]<<' ';
        std::cout<<H<<'\n';
    }
}
void widths(int idx,int rem){
    if(idx<runs-1){
        for(int j=1;j<=rem-(runs-1-idx);++j){width[idx]=j;widths(idx+1,rem-j);}
        return;
    }
    width[idx]=rem;
    Word sum=0;
    for(int j=0;j<runs;++j){mask[j]=(Word(1)<<width[j])-1;sum+=mask[j];}
    H=64-__builtin_clzll(sum*sum);
    const int d=runs-1,D=1<<(d-1);
    vertex_cap=d*D*H;cap=vertex_cap+d*D;
    if(2*(cap+k)>num_limbs*64){std::cerr<<"limb capacity exceeded\n";std::exit(2);}
    Limbs init{};init[0]=mask[0]*mask[0];
    solve(1,init);++shapes;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    runs=std::atoi(argv[1]);k=std::atoi(argv[2]);
    if(k<2||k>20||runs<2||runs>k||runs>7)return 2;
    widths(0,k);
    std::cerr<<shapes<<" shapes, "<<nodes<<" prefix nodes, "<<checked<<" final tests, "<<hits<<" hits\n";
}
