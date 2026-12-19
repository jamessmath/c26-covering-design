// Independent NL-2 M enumeration. Coordinate i denotes original coordinate i+2.
#include <bits/stdc++.h>
using namespace std;
using Row=unsigned short;
using List=vector<Row>;
int wt(int x){return __builtin_popcount(x);}
bool lessrow(int a,int b){return pair(wt(a),a)<pair(wt(b),b);}
int advance_order(int ties,int x){
  // If adjacent tail columns agree so far, the earlier must have the larger next bit.
  if(ties & (x>>1) & ~x)return -1;
  return ties & ~(x^(x>>1));
}
constexpr int init=0x3f0; // adjacent pairs beginning at 4..9
set<List> reference[6],found[6];
void expand(){
 ifstream in("nl2_surviving_M.txt"); int c,e,n;
 vector<List> data[6];
 while(in>>c>>e>>n){
  List a(n);for(auto &x:a){in>>x;x>>=2;}data[c].push_back(a);
 }
 assert(data[2].size()==6342 && data[3].size()==54);
 // Group equal source rows by mask across all inputs for fast table lookup.
 array<int,11> p; iota(p.begin(),p.end(),0);
 do{
  if(p[0]/2!=p[1]/2)continue;
  do{
   int t[2048]={};
   for(int i=1;i<2048;i++)t[i]=t[i&(i-1)]|(1<<p[__builtin_ctz(i)]);
   for(int c:{2,3})for(auto &a:data[c]){
    int first=2048;
    for(auto x:a)if(wt(x)==4)first=min(first,t[x]);
    if(advance_order(init,first)<0)continue;
    List b;for(auto x:a)b.push_back(t[x]);
    sort(b.begin(),b.end(),lessrow);
    int ties=init;
    for(int x:b){ties=advance_order(ties,x);if(ties<0)break;}
    if(ties>=0)reference[c].insert(b);
   }
  }while(next_permutation(p.begin()+4,p.end()));
 }while(next_permutation(p.begin(),p.begin()+4));
}
struct Search{
 int c,g,m,r;
 int cap[11]={7,7,7,7,8,8,8,8,8,8,8};
 List chosen; long long visits=0;
 int slots(int x){int z=0;while(x){z+=cap[__builtin_ctz(x)];x&=x-1;}return z;}
 void dfs(const List &options,int budget,int ties){
  visits++;
  int need=m-chosen.size();
  if(!need){found[c].insert(chosen);return;}
  for(int i=0;i<(int)options.size();i++){
   int x=options[i],cost=wt(x)-4;
   if(cost*need>budget)break;
   int nt=advance_order(ties,x);if(nt<0)continue;
   bool ok=true;
   for(int y=x;y;y&=y-1)if(--cap[__builtin_ctz(y)]<0)ok=false;
   if(ok && (cap[0]+cap[1]<need-1 || cap[2]+cap[3]<need-1))ok=false;
   if(ok && slots(x)<r+need-1)ok=false;
   if(ok)for(int a:chosen)if(slots(a)<r+need-1){ok=false;break;}
   if(ok){
    int maxpairs=0;for(int v:cap)maxpairs+=min(g*g,v*v/4);
    if(maxpairs<g*g)ok=false;
   }
   if(ok){
    List next;
    if(need>1)for(int j=i;j<(int)options.size();j++){
     int z=options[j];if(wt(z)-4>budget-cost)break;
     if((x&z) && !(wt(z)==4 && wt(x&z)==3))next.push_back(z);
    }
    chosen.push_back(x);dfs(next,budget-cost,nt);chosen.pop_back();
   }
   for(int y=x;y;y&=y-1)++cap[__builtin_ctz(y)];
  }
 }
 void run(int k){
  c=k;g=8-c;m=9+c;r=25-m-2;
  List options;
  for(int x=1;x<2048;x++)if((x&3)&&(x&12)&&wt(x)>=4&&wt(x)<=8)options.push_back(x);
  sort(options.begin(),options.end(),lessrow);
  dfs(options,4,init);
  cout<<"c="<<c<<" nodes="<<visits<<" generated="<<found[c].size()<<endl;
 }
};
int main(){
 for(int c=5;c>=2;c--){Search s;s.run(c);}
 expand();
 for(int c=5;c>=2;c--){
  cout<<"c="<<c<<" archive expanded and filtered="<<reference[c].size()<<" equal="<<(found[c]==reference[c])<<endl;
  if(found[c]!=reference[c])return 1;
 }
}
