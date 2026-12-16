#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <random>
#include <vector>
#include <numeric>
using namespace std;
// These numerical routines only generate proposals. Use certify.py and
// branches.py to prove the resulting inequalities on closed intervals.
#ifdef SUBDIVIDE
constexpr int grid=40, history=15;
constexpr double stopping=-.00300;
#else
constexpr int grid=20, history=11;
constexpr double stopping=-.012;
#endif
namespace{
constexpr int K=6, N=24, r[]={0,13,20,26,31,35,39}, L=r[K]*N, M=grid;
using arr=array<double,L>;
double polys[8][7];
struct Node{
    double x[K+1];
    double eval(double *a)const{
        return x[0]+x[1]*a[0]+x[2]*a[1]+x[3]*a[2]+x[4]*a[3]+x[5]*a[4]+x[6]*a[5];
    }
};
struct Pair{
    Node t[M];
    void make(double a,double b){
        for(int p=0;p<M;++p){
            double lo=a>=1?.4112:a;double s=lo+(b-lo)*p/(M-1);
            auto &x=t[p].x;
            x[0]=-1/sqrt(2-2*s);
            if (a>0) {
             int pindex=int(a>=1?a:0);
             auto q=polys[pindex];
             double v=(s-.61)/.21, s0=1,s1=v;
             x[0]-=q[0];
             for(int j=1;j<=6;j++){x[0]-=s1*q[j];double w=2*v*s1-s0;s0=s1;s1=w;}
            }
            x[1]=2*s;x[2]=3*s*s-1;
            for(int j=2;j<K;++j) x[j+1]=((2*j+1)*s*x[j]-j*x[j-1])/(j+1);
        }
    }
    double get(double* a,double* grad,double mu,double &bound)const{
        double y[M],m=-1e30;
        for(int p=0;p<M;++p){
            y[p]=t[p].eval(a);m=max(m,y[p]);
        }
        bound+=m;
        double v=0,ws=0;
        // smooth maximum by the quadratic simplex prox
        double shift=m-mu;
        for(int it=0;it<(grid==20 ? 5:8);++it){
            double sum=0;int count=0;
            for(int i=0;i<M;++i){
                count+=(y[i]>shift);sum+=max(0.,y[i]-shift);
            }
            if(it&&abs(sum-mu)<mu*1e-8)break;
            shift+=(sum-mu)/max(1,count);
        }
        for(int k=0;k<K;k++)grad[k]=0;
        for(int i=0;i<M;++i){
            if(y[i]<=shift)continue;
            double s=(y[i]-shift)/mu;
            for(int k=0;k<K;k++)grad[k]+=s*t[i].x[k+1];
            v+=s*(y[i]-mu*.5*s);ws+=s;
        }
        return v;
    }
};
struct Model{
    Pair pairs[N*(N-1)/2];
    double scale[L],mu;
    arr best;
    double record=0;
    double eval(const arr& x,arr &g){
        arr F;
        double value=223.347074052;
        for(int k=0;k<L;k++){F[k]=scale[k]*x[k];g[k]=2*F[k];value+=F[k]*F[k];}
        double bound=value;
        int idx=0;
        for(int i=0;i<N;++i){
            for(int j=i+1;j<N;++j){
                double a[K],grad[K];
                for(int l=0;l<K;++l){
                    double s=0;
                    for(int t=r[l];t<r[l+1];++t)s+=F[N*t+i]*F[N*t+j];
                    a[l]=s;
                }
                value+=pairs[idx++].get(a,grad,mu,bound);
                for(int l=0;l<K;++l){
                    for(int t=r[l];t<r[l+1];++t){
                        g[N*t+i]+=grad[l]*F[N*t+j];
                        g[N*t+j]+=grad[l]*F[N*t+i];
                    }
                }
            }
        }
        if(bound<record){record=bound;best=F;}
        for(int k=0;k<L;k++)g[k]*=scale[k];
        return value;
    }
};
double dot(const arr& a, const arr& b){
    return inner_product(a.begin(),a.end(),b.begin(),0.);
}
struct Step{ arr s,y; double rho,a; };
int lbfgs(Model &m,arr&x,int maxit){
   constexpr int h=history;
   Step pairs[h];
   double rate=.01;
   arr g,u,y,w;
   double v=m.eval(x,g);
   int begin=0,end=0,n=1;
   for(int it=0;it<maxit;++it){
       if(m.record<stopping)break;
       u=g;
       for(int t=end;t>begin;--t){
           auto &p=pairs[(t-1)%h];
           p.a=dot(p.s,u)*p.rho;
           for(int i=0;i<L;++i)u[i]-=p.a*p.y[i];
       }
       for(double &s:u)s*=rate;
       for(int t=begin;t<end;++t){
           auto &p=pairs[t%h];
           double a=p.a-dot(p.y,u)*p.rho;
           for(int i=0;i<L;++i)u[i]+=p.s[i]*a;
       }
       double dn=dot(u,g),step=1.;
       double q=0;
       for(int j=0;j<20;++j){
           for(int i=0;i<L;++i)y[i]=x[i]-step*u[i];
           q=m.eval(y,w);++n;
           if(q<=v-.0001*step*dn)break;
           step*=max(.05,.5*step*dn/(q-v+step*dn));
       }
       Step &p=pairs[end%h];if(end-begin>=h)begin++;
       for(int i=0;i<L;++i){
          p.s[i]=y[i]-x[i];p.y[i]=w[i]-g[i];
       }
       double a=dot(p.s,p.y);
       if(a>1.e-16){
          p.rho=1./a;end++;rate=a/dot(p.y,p.y);
       }
       x=y;g=w;v=q;
   }
   return n;
}
}
extern "C" double minimize(double* grids, double* out, int a, int b, int c, double q, int seed){
    Model m;arr x;
    m.record=1e9;
    mt19937 rng(seed);normal_distribution<double> z;
    double avg[]={.55,.44,.329,.254,.179,.104};
    double width[]={.062,.035,.038,.035,.011,.006};
    for(int p=0;p<N*(N-1)/2;p++)m.pairs[p].make(grids[2*p],grids[2*p+1]);
    for(int l=0;l<K;l++)for(int k=r[l];k<r[l+1];k++)for(int i=k*N;i<(k+1)*N;i++){
      double s=k==r[l]?q/avg[l]:1.;
      m.scale[i]=s;
      x[i]=(k==r[l]?avg[l]:z(rng)*width[l])/s;
    }
#ifdef SUBDIVIDE
    if(seed==0)for(int i=0;i<L;++i)x[i]=out[i]/m.scale[i];
    m.mu=.0013; lbfgs(m,x,a);
    m.mu=.00020; lbfgs(m,x,b);
    m.mu=.000032; lbfgs(m,x,c);
#else
    m.mu=.002; lbfgs(m,x,a);
    m.mu=.00032; lbfgs(m,x,b);
    m.mu=.00006; lbfgs(m,x,c);
#endif
    copy(m.best.begin(),m.best.end(),out);
    return -m.record;
}

extern "C" void set(const double* v){for(int i=0;i<8;i++)for(int j=0;j<=6;j++)polys[i][j]=v[7*i+j];}

// Verify a graph-specific energy bound from integer harmonic squares.
// Tables for the chord polynomials are computed over Q in certify.py.
#include <cstdint>
#include <cstring>
#include <limits>
#include <algorithm>
using std::int64_t;
using wide = __int128;
constexpr int64_t scale = int64_t(1) << 30;
static constexpr int64_t bad = std::numeric_limits<int64_t>::min();

extern "C" int64_t check_bound(int d, int rows, int types,
    const int64_t* table, const unsigned char* slots,
    const unsigned char* ranks, const char* packed, const unsigned char* cuts) {
    if (d < 1 || d > 12 || rows <= 0 || types <= 0) return bad;
    int64_t gram[12][24][24] = {};
    for (int l=0; l<d; ++l) {
        if (ranks[l]>24) return bad;
        for (int k=0; k<ranks[l]; ++k, packed+=48) {
            std::int16_t factors[24];
            std::memcpy(factors,packed,48);
            for (int i=0; i<24; ++i)
                for (int j=i; j<24; ++j)
                    gram[l][i][j] += int64_t(factors[i])*factors[j];
        }
    }
    wide sum=0;
    for (int i=0; i<24; ++i) {
        for (int l=0; l<d; ++l) sum-=wide(gram[l][i][i])*(1<<26);
        for (int j=i+1; j<24; ++j) {
            unsigned box=*slots++;
            if (box>=unsigned(types)) return bad;
            const int64_t* p=table + int64_t(box)*rows*(d+1);
            int first=0, stop=rows;
            if (cuts) {
                first=(*cuts++)*(2*d+2);
                stop=(*cuts++)*(2*d+2);
                if (first>=stop || stop>rows) return bad;
                p+=first*(d+1);
            }
            // The input table is bounded in absolute value by 2^28.
            // With the following test every sum in the loop fits int64.
            int64_t coeff[12], size=scale, loss=0;
            for (int l=0; l<d; ++l) {
                int64_t z=gram[l][i][j];
                coeff[l]=z;
                size+=z<0 ? -z:z;
                loss+=std::min(int64_t(0),z);
            }
            if (size>=(int64_t(1)<<34)) return bad;
            int64_t minimum=std::numeric_limits<int64_t>::max();
            for (int r=first; r<stop; ++r) {
                int64_t value=scale * (*p++);
                for (int l=0; l<d; ++l) value+=coeff[l]*(*p++);
                minimum=std::min(minimum,value);
            }
            sum+=wide(minimum)+loss;
        }
    }
    // Return the lower bound rounded down, in units of 2^-42.
    if (sum<=0 || sum>=(wide(1)<<76)) return bad;
    return int64_t(sum/(1<<14));
}
