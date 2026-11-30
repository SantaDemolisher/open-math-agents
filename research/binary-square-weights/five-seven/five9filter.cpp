#include <cstdio>
#include <vector>
#include <map>
#include <algorithm>
#include <cstdint>
using namespace std;using U=uint64_t;using W=__uint128_t;
int exs[5],budget[11],weight_[5],order_[5],bound_[5];U a[5],checked,kept;
using Pair=pair<int,int>;vector<Pair> slots[9];vector<int> ready[5];map<pair<int,int>,vector<U>> memo;
bool powtwo(W x){return x && !(x&(x-1));}
int tz(W x){return (U)x?__builtin_ctzll((U)x):64+__builtin_ctzll((U)(x>>64));}
W odd(W x){return x>>tz(x);}
int len(W x){return x>>64?128-__builtin_clzll((U)(x>>64)):64-__builtin_clzll((U)x);}
int pop(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
void make(vector<U>&out,U x,int j,int h,int r){if(!r){out.push_back(x);return;}for(;j<=h-r;j++)make(out,x+(U(1)<<j),j+1,h,r-1);}
bool good(int d){W t[4];int n=0;for(auto[i,j]:slots[d])t[n++]=W(a[i])*a[j];
 if(n==1)return pop(t[0])==budget[d];
 if(n==2){
  if(budget[d]==1)return powtwo(t[0]+t[1]);
  for(int k=0;k<2;k++){W x=t[k],y=t[k^1];if(pop(x)+pop(y)==budget[d])return true;
   for(int j=0;j<len(x);j++)if(pop(x&((W(1)<<j)-1))+pop((x>>j)+y)==budget[d])return true;}
  return false;
 }
 if(budget[d]==1)return powtwo(odd(t[0]+t[1])+t[2])||powtwo(odd(t[0]+t[2])+t[1])||powtwo(odd(t[1]+t[2])+t[0]);
 return true;
}
void dfs(int k){
 if(k==5){kept++;for(auto x:exs)printf("%d ",x);for(auto x:a)printf("%llu ",(unsigned long long)x);puts("");return;}
 int i=order_[k];U store=a[i];
 auto test=[&](U x){a[i]=x;checked++;for(int d:ready[k])if(!good(d))return;dfs(k+1);};
 if(store)test(store);else for(U x:memo[{weight_[i],bound_[i]}])test(x);
 a[i]=store;
}
int main(){
 int S[]={0,1,2,3,4};for(int i=0;i<5;i++)for(int j=i;j<5;j++)slots[S[i]+S[j]].push_back({i,j});
 while(scanf("%d%d%d%d%d",&exs[0],&exs[1],&exs[2],&exs[3],&exs[4])==5){
  fill(budget,budget+9,1);for(int x:exs)budget[x]++;
  for(auto&x:weight_)scanf("%d",&x);for(auto&x:a)scanf("%llu",&x);
  for(auto&x:bound_)scanf("%d",&x);
  for(int i=0;i<5;i++){
   int limit=bound_[i];
   if(!a[i]&& !memo.count({weight_[i],limit}))make(memo[{weight_[i],limit}],1,1,limit,weight_[i]-1);
   order_[i]=i;ready[i].clear();
  }
  sort(order_,order_+5,[&](int i,int j){auto num=[&](int z){return a[z]?size_t(1):memo[{weight_[z],bound_[z]}].size();};return num(i)<num(j);});
  int level[5];for(int i=0;i<5;i++)level[order_[i]]=i;
  for(int d=0;d<9;d++){if(slots[d].empty())continue;int m=0;for(auto[i,j]:slots[d])m=max({m,level[i],level[j]});ready[m].push_back(d);}
  dfs(0);
 }
 fprintf(stderr,"assignments=%llu survivors=%llu\n",(unsigned long long)checked,(unsigned long long)kept);
}
