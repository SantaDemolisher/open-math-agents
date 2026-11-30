#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
struct Term{int i,j,d;};
struct Slot{int degree,ex,known;std::vector<Term> term;};
int m,T,K,nslots;
std::vector<int> s,t,odd,order;
std::vector<Slot> slots;
int lower(const Slot& sl){
    int w=0;
    for(auto tr:sl.term){
        if(!odd[tr.i] || !odd[tr.j])return 1+sl.ex;
        w+=(odd[tr.i]*odd[tr.j])<<tr.d;
    }
    int r=__builtin_popcount(w% (1<<K))+(w >= (1<<K));
    return std::max(1+sl.ex,sl.known+r);
}
bool visit(int pos){
    int total=0;
    for(const Slot& sl:slots){
        int w=lower(sl);
        if(!sl.ex && w>1)return false;
        total+=w;
    }
    if(total>T)return false;
    if(pos==int(order.size()))return true;
    int i=order[pos];
    for(odd[i]=1;odd[i]<(1<<K);odd[i]+=2)if(visit(pos+1))return true;
    odd[i]=0;
    return false;
}
int main(){
    int count=0,alive=0;
    while(std::cin>>m>>T>>K>>nslots){
        s.resize(m);t.resize(m);for(auto&x:s)std::cin>>x;for(auto&x:t)std::cin>>x;
        odd.assign(m,0);for(int& v:odd)std::cin>>v;slots.clear();order.clear();
        for(int j=0;j<nslots;++j){
            int k;Slot a;
            std::cin>>a.degree>>a.ex>>a.known>>k;
            for(int r=0;r<k;++r){Term tr;std::cin>>tr.i>>tr.j>>tr.d;a.term.push_back(tr);}

            slots.push_back(a);
        }
        for(int i=0;i<m;++i)if(!odd[i])order.push_back(i);
        if(visit(0)){++alive;std::cout<<count<<" : ";for(int x:odd)std::cout<<x<<' ';std::cout<<'\n';}
        ++count;
    }
    std::cerr<<count<<" profiles, "<<alive<<" modular survivors\n";
}
