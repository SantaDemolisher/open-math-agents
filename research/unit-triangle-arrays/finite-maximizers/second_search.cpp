// Enumerate integer cell patterns up to the choice of two extremal cells.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
#include <cmath>

struct Point { int x,y; };
static int target,span,best,diamsq;
static long long nodes=0;
static auto lastcheck=std::chrono::steady_clock::now();

bool bad(Point p,Point q,Point r) {
    int x=q.x-p.x,y=q.y-p.y,z=r.x-p.x,w=r.y-p.y;
    int diameter2=std::max({x*x+y*y,z*z+w*w,(z-x)*(z-x)+(w-y)*(w-y)});
    std::int64_t residual=abs(x*w-y*z)-2*target;
    return diameter2>diamsq || residual*residual<=4*diameter2;
}

void visit(const std::vector<Point>& pts,std::vector<int>& chosen,const std::vector<int>& candidates) {
    ++nodes;
    if(static_cast<int>(chosen.size())>best) {
        if(!candidates.empty()){std::cerr<<"larger configuration";std::exit(3);} std::cout<<"form "<<chosen.size();
        for(int i:chosen) std::cout<<" ("<<pts[i].x<<","<<pts[i].y<<")";
        std::cout<<std::endl;return;
    }
    if(chosen.size()+candidates.size()<=static_cast<unsigned>(best)) return;
    auto compatible=[&](int i,int j){
        for(int k:chosen) if(bad(pts[k],pts[i],pts[j])) return false;
        return true;
    };
    // Each color is pairwise incompatible in this node. A completion uses at most one vertex of each.
    std::vector<std::vector<int>> colors;
    for(int i:candidates) {
        size_t c=0;
        for(;c<colors.size();++c) {
            if(std::none_of(colors[c].begin(),colors[c].end(),[&](int j){return compatible(i,j);})) break;
        }
        if(c==colors.size()) colors.emplace_back();
        colors[c].push_back(i);
    }
    if(chosen.size()+colors.size()<=static_cast<unsigned>(best)) return;
    std::vector<int> remaining;
    for(size_t c=0;c<colors.size();++c) for(int i:colors[c]) {
        if(chosen.size()+c+1>static_cast<unsigned>(best)) {
            std::vector<int> keep;
            for(int j:remaining) if(compatible(i,j)) keep.push_back(j);
            chosen.push_back(i);
            visit(pts,chosen,keep);
            chosen.pop_back();
        }
        remaining.push_back(i);
    }
}

int main(int argc,char** argv) {
    if(argc<2 || argc>3)return 1;target=std::atoi(argv[1]);if(target<1||target>1000)return 1;
    span=target-1;
    best=argc>=3?std::atoi(argv[2]):1;

    for(int width=1;width<=span;++width) {
        for(int b=0;b<=width;++b) {
            diamsq=width*width+b*b;
            if(diamsq>=target*target)continue;
            std::vector<Point> pts={{0,0},{width,b}};
            int D=static_cast<int>(std::sqrt(diamsq));
            for(int x=width-D;x<=D;++x) for(int y=b-D;y<=D;++y) {
                Point p={x,y}; if((x==0&&y==0)||(x==width&&y==b))continue;
                if(!bad(pts[0],pts[1],p))pts.push_back(p);
            }
            std::vector<int> chosen={0,1}, candidates(pts.size()-2);
            std::iota(candidates.begin(),candidates.end(),2);
            visit(pts,chosen,candidates);
        }
        std::cout<<"width "<<width<<" cap "<<best<<" nodes "<<nodes<<std::endl;
    }
    std::cout<<"upper "<<target<<" "<<best<<" "<<nodes<<std::endl;
}
