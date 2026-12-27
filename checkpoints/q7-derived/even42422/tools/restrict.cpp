#include <array>
#include <vector>
#include <cassert>
#include <cstdint>
using U=uint32_t;
struct Edge {U x,y,p;};
using Mask=std::array<uint64_t,7>;
extern "C" U project(U n,U k,const Edge*in,const Mask*base,const Mask*a,Edge*out,U*used){
 std::vector<U> ref(n);std::vector<Mask> m(n);
 auto bit=[](const Mask&v,U b){return (v[b/64]>>(b%64))&1;};
 auto set=[](Mask&v,U b){v[b/64]^=uint64_t(1)<<(b%64);};
 U size=1;while(size<2*n)size*=2;
 std::vector<U> tab(size);U top=k;
 std::vector<char> seen(n);seen[n-1]=1;
 for(U i=n;i-->k;)if(seen[i]){
  auto [x,y,p]=in[i];assert(x<i&&y<i&&p<=216);
  if(!bit(*a,2*p+1))seen[x]=1;
  if(!bit(*a,2*p))seen[y]=1;
 }
 for(U i=0;i<k;i++){ref[i]=i;for(int j=0;j<7;j++)m[i][j]=base[i][j]&~(*a)[j];}
 for(U i=k;i<n;i++)if(seen[i]){
  auto [x,y,p]=in[i];x=ref[x];y=ref[y];U b=2*p;
  if(bit(*a,b)){ref[i]=x;continue;}
  if(bit(*a,b+1)){ref[i]=y;continue;}
  if(!bit(m[x],b)){ref[i]=x;continue;}
  if(!bit(m[y],b+1)){ref[i]=y;continue;}
  Mask r;for(int j=0;j<7;j++)r[j]=m[x][j]|m[y][j];
  set(r,b);set(r,b+1);
  uint64_t h=17;for(auto w:r)h=(h^w)*0x9e3779b97f4a7c15ull;
  U s=(h>>32)&(size-1);
  while(tab[s]&&m[tab[s]]!=r)s=(s+1)&(size-1);
  if(!tab[s]){tab[s]=top;m[top]=r;out[top++]={x,y,p};}
  ref[i]=tab[s];
  if(r==Mask{}){ref[n-1]=ref[i];break;}
 }
 U goal=ref[n-1];if(goal<k||m[goal]!=Mask{})return 0;
 seen.assign(top,0);seen[goal]=1;
 for(U i=top;i-->k;)if(seen[i])seen[out[i].x]=seen[out[i].y]=1;
 U j=k;for(U i=1;i<k;i++)used[i]=seen[i];
 for(U i=k;i<top;i++)if(seen[i]){auto [x,y,p]=out[i];ref[i]=j;out[j++]={ref[x],ref[y],p};}
 return j;
}
