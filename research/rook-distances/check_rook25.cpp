// Exhaustive minimum search for the 25-rook, 13-distance feasibility question.
// Every partial placement contains a subset of the distances in all its completions.
#include <array>
#include <set>
#include <stdexcept>
#include <cstdint>
#include <iostream>

class Search {
 public:
  static constexpr int size = 25;
  static constexpr int cap = 13;

  static constexpr std::array<int,size> columns{0,1,4,10,12,17,24,20,6,14,22,3,9,19,5,2,7,8,11,13,15,16,18,21,23};

  void run() {
    search(0, 0, 0);
    if (solutions!=0) throw std::runtime_error("Found a placement with thirteen distances");
    std::set<int> achieved;
    for (int x=0;x<size;x++) for (int y=0;y<x;y++) {
      const int rx=5*(x%5)+4-x/5, ry=5*(y%5)+4-y/5;
      achieved.insert((x-y)*(x-y)+(rx-ry)*(rx-ry));
    }
    if (achieved.size()!=14) throw std::runtime_error("Construction does not match lower bound");
    std::cout << "Verified 25-rook minimum: " << achieved.size() << "\n";
    for (int i = 0; i <= size; ++i) {
      std::cout << i << " " << surviving[i] << "\n";
    }
  }

 private:
  std::array<int,size> rows{};
  std::array<unsigned int,2*size*size> counts{};
  std::array<std::uint64_t,size+1> surviving{};
  std::uint64_t solutions=0;

  void search(int col, unsigned int used, int distinct) {
    ++surviving[col];
    if (col==size) {
      ++solutions;
      return;
    }
    for (int row=0;row<size;++row) {
      if (used & (1u << row)) continue;
      // Reflect in the horizontal midline; each unrestricted solution has a
      // reflection with first row <= 12; the central row is explicitly included.
      if (col==0 && row>size/2) break;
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
        search(col+1,used | (1u << row),next);
      }
      for (int k=0;k<checked;++k) --counts[inserted[k]];
    }
  }
};

int main() { Search().run(); }
