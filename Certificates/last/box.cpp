// Integer interval lower bounds for the angular transfer proof. C++20 arithmetic shifts.
// sqrt and acos only propose integers. All decisions use checked integer bounds.
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <iostream>
#include <array>
using namespace std;
using I=int64_t;
using W=__int128;
constexpr int P=40;
constexpr I U=I(1)<<P, cap=I(1)<<60;
inline void check(bool ok){ if(!ok)abort(); }
inline I narrow(W x){check(-cap<=x&&x<=cap);return I(x);}
struct B{
    I l,h;
    B():l(0),h(0){}
    B(I x):l(x),h(x){check(-cap<=x&&x<=cap);}
    B(I a,I b):l(a),h(b){check(-cap<=a&&a<=b&&b<=cap);}
};
inline B operator+(B a,B b){return {a.l+b.l,a.h+b.h};}
inline B operator-(B a,B b){return {a.l-b.h,a.h-b.l};}
inline B operator-(B a){return {-a.h,-a.l};}
inline B operator*(B a,B b){
    W p=W(a.l)*b.l,q=W(a.l)*b.h,r=W(a.h)*b.l,s=W(a.h)*b.h;
    return {narrow(min(min(p,q),min(r,s))>>P),narrow((max(max(p,q),max(r,s))+U-1)>>P)};
}
inline B half(B a){return {a.l>>1,(a.h+1)>>1};}
inline B inv(B a){
    check(a.l>0);
    return {narrow(W(U)*U/a.h),narrow((W(U)*U+a.l-1)/a.l)};
}
I isqrt(I v){
    check(v>=0);W y=W(v)*U;
    double proposal=std::sqrt(double(y));
    check(std::isfinite(proposal) && proposal>=0 && proposal<double(cap));
    I t=I(proposal);
    while(W(t)*t>y)--t;
    while(W(t+1)*(t+1)<=y)++t;
    return t;
}
inline B root(B a){return {isqrt(a.l),isqrt(a.h)+1};}
inline B ratio(I n,I d){
    check(d>0&&n>=0);return {narrow(W(n)*U/d),narrow((W(n)*U+d-1)/d)};
}
B acosp(B x){
    // For z in [0,3], cos z lies between its degree 22 and 24 Taylor sums.
    check(-U<x.l&&x.h<U);
    double proposal=std::acos(double(x.h)/U)*U;
    check(std::isfinite(proposal) && proposal>=0 && proposal<=4*double(U));
    I t=I(proposal);
    for(I rad=128;rad<(I(1)<<27);rad*=4){
        I x0=t-rad;
        if(x0<=0)return B(0);
        check(x0<3*U);
        B s=B(x0)*x0,v=U;
        static const auto coef=[](){array<B,12> r;for(int i=1;i<=11;i++)r[i]=ratio(1,2*i*(2*i-1));return r;}();
        for(int i=11;i>=1;--i)v=B(U)-s*v*coef[i];
        if(v.l>=x.h)return B(x0);
    }
    abort();
}
struct Poly{
    int n; B a[17];
    void read(){check(bool(cin>>n)&&n>0&&n<=16);
        for(int i=0;i<n;++i){
            I x;check(bool(cin>>x) && -cap<=x && x<cap);
            a[i]=B(x,x+1);
        }
    }
    B val(B v)const{
        B x=a[n-1];for(int j=n-2;j>=0;j--)x=x*v+a[j];return x;
    }
    B der(B t,B d)const{
        // synthetic Taylor shift to midpoint
        B s[17]; s[0]=a[n-1];
        for(int j=1;j<n;j++){
            s[j]=s[j-1];for(int k=j-1;k>=1;k--)s[k]=s[k]*t+s[k-1];
            s[0]=s[0]*t+a[n-1-j];
        }
        B v=0;
        for(int j=n-1;j>=1;--j)v=v*d+B(narrow(W(s[j].l)*j),narrow(W(s[j].h)*j));
        return v;
    }
};
struct Range{I l,h;};
struct Axis{
    Range bounds;
    B t,mid,rad,p,dp,h,h0,dh;
    void init(Range r,const Poly &f,const Poly &g,bool face){
        bounds=r;t=B(r.l,r.h);mid=(r.l+r.h)>>1;rad=r.h-mid.l;
        B d=B(-rad.l,rad.l);
        B im=inv(root(B(2*U)-mid-mid));B it=inv(root(B(2*U)-t-t));
        p=f.val(mid)+(face?half(im):im);dp=f.der(mid,d)+(face?half(it*it*it):it*it*it);
        if(face){h0=g.val(mid);dh=g.der(mid,d);h=h0+dh*d;}
    }
};
I nnode;B one=U;
inline void tick(){check(nnode<(I(1)<<62));++nnode;}
inline I mag(B a){return max(a.h,-a.l);}
void uni(Range r,const Poly &p,I& bound,int depth){
    tick();check(depth<42);
    Axis x;x.init(r,p,p,false);
    if(x.p.l<bound)bound=x.p.l-250;
    if(x.p.l-(x.rad*mag(x.dp)).h>=bound)return;
    if(x.dp.l>=0||x.dp.h<=0){
        B t=x.dp.l>=0?r.l:r.h;
        bound=min(bound,(p.val(t)+inv(root(B(2*U)-t-t))).l);
        return;
    }
    if(r.h-r.l<=1){bound=min(bound,x.p.l-(x.rad*mag(x.dp)).h);return;}
    uni({r.l,x.mid.l},p,bound,depth+1);
    uni({x.mid.l,r.h},p,bound,depth+1);
}
using Box=array<Axis,3>;
struct Face{
    Poly f[3],g[3];
    B lambda[3];I loss;
    void init(Box &b,int i,Range r){b[i].init(r,f[i],g[i],true);}
    I center(const Box &b)const{
        B a[3]={b[0].mid,b[1].mid,b[2].mid};
        B s=a[0]+a[1]+a[2]; B v=one+a[0]*a[1]*a[2]*B(2*U);
        B e=0;
        for(int i=0;i<3;i++){v=v-a[i]*a[i];e=e+b[i].h0*(one+a[i]+a[i]-s);}
        B value=-e*inv(root(v));
        for(int i=0;i<3;i++){
            B u=a[(i+1)%3],w=a[(i+2)%3];
            B co=(a[i]-u*w)*inv(root((one-u*u)*(one-w*w)));
            value=value+b[i].p+lambda[i]*acosp(co);
        }
        return value.l;
    }
    void visit(Box &b,I& bound,int depth)const{
        tick();check(depth<75);
        int axis=0;
        B u[3]={b[0].t,b[1].t,b[2].t};
        B det=one+b[0].mid*b[1].mid*b[2].mid*B(2*U);
        B E[3],H=0,G=0;
        for(int i=0;i<3;i++){
            const int j=(i+1)%3,k=(i+2)%3;
            det=det-b[i].mid*b[i].mid+B(2*U)*(u[j]*u[k]-u[i])*B(-b[i].rad.l,b[i].rad.l);
            E[i]=one+u[i]-u[j]-u[k];
            G=G+E[i]*b[i].h;H=H+b[i].h;
            if(b[i].rad.h>b[axis].rad.h)axis=i;
        }
        if(det.l>U/1024){
            B h=inv(root(det)),R=G*inv(det),grad[3];
            I err=0;int fixed=-1;I fixspan=0,worst=0;
            for(int i=0;i<3;i++){
                int j=(i+1)%3,k=(i+2)%3;
                B z=half(lambda[j]+lambda[k])*(u[j]+u[k])*inv(one+u[i])+half(lambda[j]-lambda[k])*(u[k]-u[j])*inv(one-u[i])-lambda[i];
                z=z-b[i].dh*E[i]-b[i].h+b[j].h+b[k].h+R*(u[j]*u[k]-u[i]);
                grad[i]=b[i].dp+h*z;
                I gain=(b[i].rad*mag(grad[i])).h;err+=gain;
                if(gain>worst){worst=gain;axis=i;}
                if((grad[i].l>=0||grad[i].h<=0)&&b[i].rad.h>fixspan){fixed=i;fixspan=b[i].rad.h;}
            }
            if(fixed>=0){
                Axis old=b[fixed];I t=grad[fixed].l>=0?old.t.l:old.t.h;
                b[fixed].init({t,t},f[fixed],g[fixed],true);
                visit(b,bound,depth+1);b[fixed]=old;return;
            }
            I p=center(b);
            if(p<bound)bound=p-loss;
            if(p-err>=bound)return;
            if(b[axis].rad.h<=1){bound=min(bound,p-err);return;}
        }
        Axis old=b[axis];I m=old.mid.l;
        check(old.t.l<m&&m<old.t.h);
        b[axis].init({old.t.l,m},f[axis],g[axis],true);visit(b,bound,depth+1);
        b[axis].init({m,old.t.h},f[axis],g[axis],true);visit(b,bound,depth+1);b[axis]=old;
    }
};
int main(){
    int n,m;I tol;
    check(bool(cin>>n>>m>>tol)&&n==210&&m==44&&tol>0&&tol<U/100);
    nnode=0;Poly p;
    for(int i=0;i<n;i++){
        Range r;I t;check(bool(cin>>r.l>>r.h>>t));
        check(-U<=r.l&&r.l<r.h&&r.h<U);p.read();uni(r,p,t,0);cout<<t<<"\n";
    }
    cerr<<"univariate nodes "<<nnode<<endl;nnode=0;
    Face f;f.loss=tol;
    I a=ratio(4112,10000).l,b=ratio(811,1000).h,c0=ratio(54,100).l;
    for(int h=0;h<m;h++){
        I floor;check(bool(cin>>floor));Range v[3];
        for(int j=0;j<3;j++){
            I k;check(bool(cin>>k)&&k>=0&&k<U*20);f.lambda[j]=k;f.f[j].read();f.g[j].read();
            check(bool(cin>>v[j].l>>v[j].h));check(a<=v[j].l&&v[j].l<=v[j].h&&v[j].h<=b);
        }
        for(int i=0;i<3;i++){
            Box X;
            bool ok=true;
            for(int j=0;j<3;j++){
                I lo=max(i==j?a:c0,v[j].l),hi=v[j].h;
                if(lo>hi){ok=false;break;}
                f.init(X,j,{lo,hi});
            }
            if(!ok)continue;
            f.visit(X,floor,0);
        }
        cout<<floor<<"\n";if(h%10==0)cerr<<"face "<<h<<" nodes "<<nnode<<endl;
    }
    cerr<<"face nodes "<<nnode<<endl;
    cin>>ws;check(cin.eof());
}
