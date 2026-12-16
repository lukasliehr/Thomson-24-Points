// Fast reusable Legendre inequalities, N=24. No optimizer is used in acceptance.
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <bit>
#include <cstdio>
#include <algorithm>
#include <string>
#include <fstream>
#include <limits>
#include <ctime>
#include <iostream>
#include <iomanip>
#include <vector>
#include <chrono>
#include <omp.h>
namespace {
using I=int64_t;
using Wide=__int128;
using UI=uint32_t;
constexpr int N=24, K=6;
constexpr I UNIT=I(1)<<23;
constexpr int N0=112,N1=448;
static_assert(std::numeric_limits<double>::digits>=53);
inline void need(bool b){if(!b)std::abort();}
using Key=char[48];
struct Graph{
 UI adj[N];
 int tag[N][N],deg[N],sq[N][N];
 int n4,n7;
 void read(const char*row){
    need(row[0]=='W' && row[47]=='\n');
    std::fill_n(adj,N,UI(0));
    for(int q=1;q<=46;++q)need(row[q]>=63 && row[q]<=126);
    for(int j=0,t=0;j<N;++j)for(int i=0;i<j;++i,++t){
       UI v=((row[1+t/6]-63)>>(5-t%6))&1;
       adj[i]|=v<<j;adj[j]|=v<<i;
    }
    int sum=0;n4=n7=0;
    for(int i=0;i<N;++i){
       deg[i]=std::popcount(adj[i]);sum+=deg[i];
       need(deg[i]>=4&&deg[i]<=7);
       n4+=deg[i]==4;n7+=deg[i]==7;
       for(int j=0;j<=i;++j){
          int c=std::popcount(adj[i]&adj[j]);
          bool edge=(adj[i]>>j)&1;
          need(!edge||c==2);
          tag[i][j]=tag[j][i]=edge?8:c;
          sq[i][j]=sq[j][i]=c;
       }
    }
    need(sum==132);
 }
};
template<int Rows>struct Table{
 alignas(64) double a[9][7][Rows];
 void read(std::istream &in){
   for(auto &b:a)for(int j=0;j<Rows;++j)for(int k=0;k<7;++k){
       int val;need(bool(in>>val));need(val>-(1<<26)&&val<(1<<26));
       b[k][j]=val;
   }
 }
 I lower(int tag,const int *z) const {
   const auto &b=a[tag];
   // All products and partial sums below are exact integers of magnitude < 2^53.
   // The denominator is 2^46. Negative z requires a one-unit correction.
   I loss=-12*UNIT;
   for(int j=0;j<6;++j)loss+=std::min(0,z[j]);
   double low=0x1p53;
   #pragma omp simd reduction(min:low)
   for(int j=0;j<Rows;++j){
       double v=b[0][j]*UNIT;
       for(int k=0;k<6;++k)v+=b[1+k][j]*z[k];
       low=std::min(low,v);
   }
   return I(low)+loss;
 }
};
constexpr I bad=-(I(1)<<60);
// A factor is represented by 24 signed-short columns. Only produced values enter the proof.
using Factor=int16_t[6][24][24];
struct Gram{
 int z[N][N][6];I diag;
 bool form(const Factor &f,const int *uniform){
    diag=0;
    for(int i=0;i<N;++i)for(int j=0;j<=i;++j){
        I size=UNIT;
        for(int k=0;k<6;++k){
           int t=0;
           #pragma omp simd reduction(+:t)
           for(int h=0;h<N;++h)t+=int(f[k][i][h])*int(f[k][j][h]);
           I r=I(t)+I(uniform[k])*uniform[k];
           if(i==j)diag+=r;
           z[i][j][k]=int(r>>7);
           size+=std::abs(z[i][j][k]);
        }
        if(size>=I(1)<<27)return false;
    }
    return true;
 }
 template<int Rows>I evaluate(const Graph &g,const Table<Rows>&t)const{
   I total=-(diag<<16);
   for(int i=1;i<N;++i)for(int j=0;j<i;++j)total+=t.lower(g.tag[i][j],z[i][j]);
   return total;
 }
};
inline bool accept(I s){return Wide(s)*1000000000>Wide(223347074052LL)*(I(1)<<46);}
struct Candidate{
 // Fixed formula furnishing factors. Accuracy is unimportant here.
 int uniform[6];
 double coeff[50][6];
 double lookup[4][4][6][6];
 Table<N0> coarse;Table<N1> fine;
 void read(const char*file){
   std::ifstream in(file);
   int scale;need(bool(in>>scale)&&scale>=0&&scale<=10000000);
   for(int&v:uniform)need(bool(in>>v)&&v>=-32768&&v<=32767);
   for(int k=0;k<6;++k)for(auto&c:coeff){
      I t;need(bool(in>>t)&&t>=-100000000000LL&&t<=100000000000LL);
      c[k]=double(t)*(32768./1.e10);
   }
   for(int u=0;u<4;++u)for(int v=0;v<4;++v)for(int t=0;t<6;++t)for(int k=0;k<6;++k){
       double d=v-1.5;
       lookup[u][v][t][k]=coeff[t][k]+coeff[11+t][k]*d+(t?coeff[16+t][k]*(u-1.5):0)+coeff[22+t][k]*(d*d-1.25);
   }
   coarse.read(in);fine.read(in);in>>std::ws;need(in.eof());
 }
 void propose(const Graph &g,Factor &f)const{
    alignas(64) double feat[20][N][N]={},D[N][N]={},C[N][N]={},A[N][N]={},R[N][N]={},E[N][N]={},U[N][N],H[N][N],Y[N][N];
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        double t=(g.adj[i]>>j)&1;
        A[i][j]=t;
        D[i][j]=(i==j?g.deg[i]-5.5:0.);
        C[i][j]=(t-D[i][j])*.25;
        R[i][j]=g.tag[i][j]==0;
        E[i][j]=g.tag[i][j]==2;
        if(R[i][j])for(UI m=g.adj[i];m;m&=m-1)if(g.sq[std::countr_zero(m)][j]){R[i][j]=0;break;}
    }
    using Mat=double[N][N];
    auto mul=[](Mat &p,const Mat&a,const Mat&b){
       for(int i=0;i<N;i++)for(int j=0;j<N;j++)p[i][j]=0;
       for(int i=0;i<N;i++)for(int k=0;k<N;k++)if(a[i][k]!=0)
          for(int j=0;j<N;j++)p[i][j]+=a[i][k]*b[k][j];
    };
    mul(H,C,C);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)H[i][j]=2*H[i][j]-(i==j);
    for(int t=0;t<4;t++){
        mul(feat[t],C,t?feat[t-1]:H);
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)feat[t][i][j]=2*feat[t][i][j]-(t==0?C:t==1?H:feat[t-2])[i][j];
    }
    mul(U,C,D);mul(Y,D,C);
    mul(feat[4],U,C);mul(feat[5],feat[4],C);mul(feat[6],C,feat[4]);mul(feat[7],U,U);mul(feat[8],Y,Y);
    mul(feat[9],C,U);mul(feat[10],Y,C);mul(feat[11],Y,D);mul(feat[12],D,feat[11]);
    mul(feat[13],A,R);mul(feat[14],R,A);mul(feat[15],R,R);mul(feat[16],A,E);mul(feat[17],E,A);mul(feat[18],R,D);mul(feat[19],D,R);
    for(int j=0;j<N;++j)for(int i=0;i<N;++i){
       int c=g.sq[i][j],tag=g.tag[i][j],id=i==j?0:tag==8?1:2+std::min(c,3);
       int a3=0,a4=0,h=0;
       for(UI t=g.adj[i];t;t&=t-1){
          int l=std::countr_zero(t);
          a3+=g.sq[l][j];
          if((g.adj[j]>>l)&1)h+=2*g.deg[l]-11;
       }
       if(id==2)for(int l=0;l<N;++l)a4+=g.sq[i][l]*g.sq[l][j];
       const auto &base=lookup[g.deg[i]-4][g.deg[j]-4][id];
       for(int k=0;k<6;++k){
          double z=base[k]+coeff[28][k]*(h/6.);
          if(id==1)z+=coeff[8][k]*((a3-9)*.25);
          if(id==2)z+=coeff[6][k]*(a3==0)+coeff[7][k]*(std::min(a3,5)*.25)+coeff[29][k]*(a4/25.);
          if(id==3)z+=coeff[10][k]*((a3-4)*.25);
          if(id==4)z+=coeff[9][k]*((a3-6)*.2);
          for(int v=0;v<20;v++)z+=coeff[v+30][k]*feat[v][i][j];
          f[k][j][i]=int16_t(std::clamp(std::nearbyint(z),-(i==j?20000.:8000.),(i==j?20000.:8000.)));
       }
    }
 }
 int check(const Graph &g, I &value)const{
   Factor f;propose(g,f);
   Gram G;if(!G.form(f,uniform)){value=bad;return 0;}
   value=G.evaluate(g,coarse);
   if(accept(value))return 1;
   value=G.evaluate(g,fine);
   return accept(value)?2:0;
 }
} solver;
}
int main(int argc,char**argv){
 need(argc==5);
 solver.read(argv[1]);
 std::ifstream in(argv[2],std::ios::binary);
 std::ofstream out(argv[3],std::ios::binary);
 need(in.good()&&out.good());
 int threads=std::atoi(argv[4]);need(threads>0&&threads<=96);

 constexpr int BLOCK=16384;
 std::vector<char> buf(BLOCK*48);std::vector<int>code(BLOCK);
 std::vector<I>values(BLOCK);
 int n=0,c1=0,c2=0;
 auto start=std::chrono::steady_clock::now();auto t0=std::clock();
 I worst=std::numeric_limits<I>::max();
 while(true){
    constexpr int q=BLOCK;in.read(buf.data(),48*q);need(!in.bad());
    int m=in.gcount();need(!(m%48));m/=48;
    if(!m){need(in.eof());break;}
    #pragma omp parallel for schedule(static) num_threads(threads)
    for(int i=0;i<m;i++){
       Graph g;g.read(buf.data()+i*48);code[i]=solver.check(g,values[i]);
    }
    for(int i=0;i<m;++i){
       if(!code[i])out.write(buf.data()+i*48,48);
       else {
          worst=std::min(worst,values[i]);
          c1+=code[i]==1;c2+=code[i]==2;
       }
    }
    n+=m;
    if(n%(BLOCK*16)==0||m<BLOCK){
       double s=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
       std::cout<<"records "<<n<<" coarse "<<c1<<" fine "<<c2<<" remain "<<n-c1-c2<<" elapsed "<<s<<" CPU "<<double(std::clock()-t0)/CLOCKS_PER_SEC<<" min bound "<<std::setprecision(14)<<std::ldexp(double(worst),-46)<<std::endl;
    }
    if(m<q){need(in.eof());break;}
 }
 out.close();need(!out.fail());
 std::cout<<"PASS "<<n<<" accepted "<<c1+c2<<" unresolved "<<n-c1-c2<<std::endl;
}
