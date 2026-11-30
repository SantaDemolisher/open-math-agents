#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <cstdlib>

using Word = std::uint64_t;
using Limbs = std::array<Word, 20>;

// Add a small coefficient times a power of two into a nonnegative integer.
void add(Limbs &v, Word c, int e) {
    int i = e / 64;
    const int r = e % 64;
    const Word lo = c << r;
    const Word hi = r ? c >> (64-r) : 0;
    const Word old = v[i];
    v[i] += lo;
    Word carry = hi + (v[i] < old);
    while (carry) {
        ++i;
        assert(i < static_cast<int>(v.size()));
        const Word before = v[i];
        v[i] += carry;
        carry = v[i] < before;
    }
}
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    const int k=std::atoi(argv[1]);if(k<4 || k>18)return 2;
    std::uint64_t checked=0;
    for (int a=1;a<=k-3;++a) for (int b=1;a+b<=k-2;++b) for (int c=1;a+b+c<=k-1;++c) {
        const int d=k-a-b-c;
        std::array<int,4> width{a,b,c,d};
        std::array<Word,4> run;
        Word sum=0;
        for(int j=0;j<4;++j){run[j]=(Word(1)<<width[j])-1;sum+=run[j];}
        const int H=64-__builtin_clzll(sum*sum);
        // Any unbounded solution cell has a witness in (12H,12H+12].
        const int bound=12*H+12;
        assert(2*bound+H<int(Limbs{}.size()*64));
        const Word A=run[0],B=run[1],C=run[2],D=run[3];
        for(int p=a+1;p+b+c+2<=bound;++p){
            Limbs low{};
            add(low,A*A,0);add(low,2*A*B,p);add(low,B*B,2*p);
            for(int q=p+b+1;q+c+1<=bound;++q){
                auto mid=low;
                add(mid,2*A*C,q);add(mid,2*B*C,p+q);add(mid,C*C,2*q);
                for(int h=std::max(q+c+1,12*H+1);h<=bound;++h){
                    ++checked;
                    auto full=mid;
                    add(full,2*A*D,h);add(full,2*B*D,p+h);
                    add(full,2*C*D,q+h);add(full,D*D,2*h);
                    int w=0;
                    for(Word limb:full)w+=__builtin_popcountll(limb);
                    if(w==k)std::cout<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<p<<' '<<q<<' '<<h<<' '<<H<<'\n';
                }
            }
        }
    }
    std::cerr<<checked<<" parameter tuples checked\n";
}
