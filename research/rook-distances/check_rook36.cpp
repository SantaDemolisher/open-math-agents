// Exhaustive minimum search for the 36-rook, 18-distance feasibility question.
// Every partial placement contains a subset of the distances in all its completions.
#include <array>
#include <cstdlib>
#include <set>
#include <stdexcept>
#include <cstdint>
#include <iostream>

class Search {
 public:
  static constexpr int size = 36;
  static constexpr int cap = 18;

  static constexpr std::array<int,size> columns{0,1,4,9,15,22,32,34,25,12,28,18,7,30,3,20,35,5,10,14,16,19,31,23,26,11,13,17,21,24,27,29,33,2,6,8};

  void run(int first, int second) {
    firstRow=first; secondRow=second;
    search(0, 0, 0);
    if (solutions!=0) throw std::runtime_error("Found a placement with eighteen distances");
    std::set<int> achieved;
    for (int x=0;x<size;x++) for (int y=0;y<x;y++) {
      const int rx=6*(x%6)+5-x/6, ry=6*(y%6)+5-y/6;
      achieved.insert((x-y)*(x-y)+(rx-ry)*(rx-ry));
    }
    if (achieved.size()!=19) throw std::runtime_error("Construction does not match lower bound");
    std::cout << "No 18-distance completions for first rows " << firstRow << ", " << secondRow << "\n";
    for (int i = 0; i <= size; ++i) {
      std::cout << i << " " << surviving[i] << "\n";
    }
  }

 private:
  int firstRow=-1, secondRow=-1;
  std::array<int,size> rows{};
  std::array<unsigned int,2*size*size> counts{};
  std::array<std::uint64_t,size+1> surviving{};
  std::uint64_t solutions=0;

  void search(int col, std::uint64_t used, int distinct) {
    ++surviving[col];
    if (col==size) {
      ++solutions;
      return;
    }
    for (int row=0;row<size;++row) {
      if (used & (std::uint64_t(1) << row)) continue;
      // Reflect in the horizontal midline; each unrestricted solution has a
      // reflection with first row below 18, and there is no central fixed row.
      if (col==0 && row>=size/2) break;
      if (col==0 && firstRow>=0 && row!=firstRow) continue;
      if (col==1 && secondRow>=0 && row!=secondRow) continue;
      int next=distinct;
      std::array<int,size> inserted{};
      int checked=0;
      for (int x=0;x<col;++x) {
        const int dx=columns[col]-columns[x], dy=row-rows[x], d=dx*dx+dy*dy;
        inserted[checked++]=d;
        if (counts[d]++==0 && ++next>cap) break;
      }
      if (next<=cap) {
        rows[col]=row;
        search(col+1,used | (std::uint64_t(1) << row),next);
      }
      for (int k=0;k<checked;++k) --counts[inserted[k]];
    }
  }
};

int main(int argc,char** argv) { Search().run(argc>1 ? std::atoi(argv[1]) : -1, argc>2 ? std::atoi(argv[2]) : -1); }
