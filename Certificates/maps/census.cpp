// Exhaustive plane triangulations of orders 6..24 with degrees in [4,7] and every triangle facial.
// Input optional target, part, modulus, split vertex count. All orientation reversals are identified.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <utility>
using namespace std;
using mask=uint32_t;
using label=unsigned char;
constexpr int N=24;
using Perm=array<label,N>;
constexpr mask bit(int i){return 1u<<i;}
inline int countbits(mask m){return __builtin_popcount(m);}
inline int lo(mask m){return __builtin_ctz(m);}
inline int pop(mask& m){int x=lo(m);m&=m-1;return x;}
inline void require(bool b){if(!b)abort();}
struct Group {
    int length=0;
    Perm p[264];
    bool minimal(int x,int a,int b) const {
        if(a>b)swap(a,b);
        for(int i=0;i<length;++i){
            const auto &s=p[i];
            if(x!=-1 && s[x]!=x){if(s[x]<x)return false;continue;}
            int y=s[a],z=s[b];
            if(y>z)swap(y,z);
            if(y<a || (y==a && z<b))return false;
        }
        return true;
    }
};
struct Root {int x,a,b;};
struct Word {
    label s[6*N];
    Perm order;
};
struct Graph {
    mask A[N]={},fours=0,sevens=0;
    int n=0;
    int deg(int v) const {return countbits(A[v]);}
    void audit() const {
        int total=0;
        for(int i=0;i<n;++i){
            require((A[i]&bit(i))==0);
            require((A[i]>>n)==0);
            require(deg(i)>=4 && deg(i)<=7);
            require(bool(fours&bit(i))==(deg(i)==4));
            require(bool(sevens&bit(i))==(deg(i)==7));
            total+=deg(i);
            for(mask r=A[i];r;){
                int j=pop(r);
                require(A[j]&bit(i));
                require(countbits(A[i]&A[j])==2);
            }
        }
        require(total==6*n-12);
    }
    void insert(int a,int c,mask bd) {
        const int v=n++;
        A[v]=bit(a)|bit(c)|bd;
        A[a]^=bit(c)|bit(v);
        A[c]^=bit(a)|bit(v);
        fours=(fours&~bd)|bit(v);
        while(bd){
            int x=pop(bd);A[x]|=bit(v);
            if(deg(x)==7)sevens|=bit(x);
        }
    }
    void split(int u,int a,int c,mask moved){
        const int v=n++;
        A[v]=bit(u)|bit(a)|bit(c)|moved;
        A[u]^=bit(v)|moved;
        A[a]|=bit(v);
        A[c]|=bit(v);
        fours=0;
        if(deg(a)==7)sevens|=bit(a);
        if(deg(c)==7)sevens|=bit(c);
        while(moved)A[pop(moved)]^=bit(u)|bit(v);
    }
    // A directed triangular start gives an ordered link traversal without geometric coordinates.
    void encode(Root r,Word &out)const{
        int pos=0,used=3;
        label code[N],left[N],right[N];
        fill_n(code,n,label(255));
        const int x=r.x,a=r.a,b=r.b;
        out.order[0]=x;out.order[1]=a;out.order[2]=b;
        code[x]=0;code[a]=1;code[b]=2;
        left[x]=a;right[x]=b;
        left[a]=b;right[a]=x;
        left[b]=x;right[b]=a;
        for(int i=0;i<n;i++){
            int u=out.order[i],y=left[u],z=right[u],d=deg(u);
            out.s[pos++]=d;
            for(int j=2;j<d;j++){
                int w=lo((A[u]&A[z])^bit(y));
                if(code[w]==255){
                    code[w]=used;out.order[used++]=w;
                    left[w]=u;right[w]=z;
                }
                out.s[pos++]=code[w];
                y=z;z=w;
            }
        }
        require(used==n && pos==5*n-12);
    }
    // Incoming reduction has been shown maximal in the inexpensive score.
    // The first initial roots belong to it, all other roots to competing reductions.
    bool canonical(Root* roots,int initial,int length,Group &out) const {
        Word best{},tmp{};
        encode(roots[0],best);
        out.length=0;
        for(int i=1;i<length;i++){
            encode(roots[i],tmp);
            int cmp=memcmp(tmp.s,best.s,5*n-12);
            if(cmp>0){
                if(i>=initial)return false;
                best=tmp;out.length=0;
            }else if(cmp==0){
                auto &p=out.p[out.length++];
                for(int j=0;j<n;++j)p[best.order[j]]=tmp.order[j];
            }
        }
        return true;
    }
    // Rank a deletion by the sorted degrees of the two vertices losing a neighbor,
    // then by those of the new diagonal.
    int dkey(int a,int c,int b,int d)const{
        int i=deg(b),j=deg(d),s=deg(a),t=deg(c);
        return (max(i,j)<<9)|(min(i,j)<<6)|(max(s,t)<<3)|min(s,t);
    }
    int starts(Root *r,int v,int a,int c,int b,int d)const{
        int m=0;
        for(int x:{a,c})if(deg(x)==max(deg(a),deg(c)))
            for(int y:{b,d})if(deg(y)==max(deg(b),deg(d)))
                r[m++]={v,x,y};
        return m;
    }
    bool accept4(int a,int c,int b,int d,bool trivial,Group& out)const{
        Root roots[192];int nr=0;
        const int v=n-1,key=dkey(a,c,b,d);
        // Tied starts are placed after space reserved for the incoming one.
        for(mask m=fours;m;){
            int x=pop(m);
            mask L=A[x];int i=lo(L);mask jl=A[i]&L;
            int k=lo(L^jl^bit(i)),j=pop(jl),l=lo(jl);
            for(int pass=0;pass<2;pass++,swap(i,j),swap(k,l)){
                if(x==v && (i==a || k==a))continue;
                int value=dkey(i,k,j,l);
                if(value<key || countbits(A[i]&A[k])!=3)continue;
                if(value>key)return false;
                nr+=starts(roots+4+nr,x,i,k,j,l);
            }
        }
        if(!nr && trivial){out.length=0;return true;}
        int initial=starts(roots,v,a,c,b,d);
        if(initial<4 && nr)memmove(roots+initial,roots+4,nr*sizeof(Root));
        return canonical(roots,initial,initial+nr,out);
    }
    bool contractible(int u,int v)const{
        mask x=A[u]&~(A[v]|bit(v)),y=A[v]&~(A[u]|bit(u));
        while(x)if(A[pop(x)]&y)return false;
        return true;
    }
    bool accept5(int from,Group &out)const{
        Root roots[264];int nr=0;
        int v=n-1;
        auto add=[&](int i,int j){
            for(mask t=A[i]&A[j];t;){
                int x=pop(t);
                roots[nr++]={i,j,x};roots[nr++]={j,i,x};
            }
        };
        add(from,v);
        for(int i=0;i<n;i++)if(deg(i)==5)
            for(mask t=A[i]&~(bit(i+1)-1);t;){
                int j=pop(t);
                if(deg(j)!=5 || (i==from && j==v))continue;
                if(contractible(i,j))add(i,j);
            }
        return canonical(roots,4,nr,out);
    }
};
int target=24,part=0,modulus=1,splitpoint=15;
uint64_t trimmed[3]={};
uint64_t cursor=0,nodes[N+1]={},buckets[N+1][N+1][4]={};
#ifdef OUTPUT
static FILE *output;
void encode6(const Graph &g){
    label key[48];
    key[0]=63+24;
    int pos=1,left=6,val=0;
    for(int i=1;i<24;i++){
        mask x=g.A[i];
        for(int j=0;j<i;j++){
            val=(val<<1)|(x&1);
            x>>=1;
            if(!--left){key[pos++]=63+val;val=0;left=6;}
        }
    }
    require(pos==47 && left==6);
    key[pos++]=10;
    require(fwrite(key,1,48,output)==48);
}
#endif
void record(const Graph &g){
    int f=countbits(g.fours),s=countbits(g.sevens),e=0;
    for(mask t=g.fours;t;)if(g.A[pop(t)]&g.fours){e|=1;break;}
    for(mask t=g.sevens;t;)if(g.A[pop(t)]&g.sevens){e|=2;break;}
#ifdef GEOMETRIC
    require(g.n==24);
    int twice=0,induced=-66;
    for(mask t=g.fours;t;){
        int i=pop(t);
        int k=countbits(g.A[i]&g.fours);
        if(k>1){++trimmed[0];return;}
        twice+=k;
    }
    for(int i=1;i<24;i++){
        mask others=(bit(i)-1)&~g.A[i];
        while(others){
            int j=pop(others);
            int k=countbits(g.A[i]&g.A[j]);
            induced+=(k*(k-1))/2;
        }
    }
    if(induced!=2*f+twice){++trimmed[1];return;}
    ++trimmed[2];
#endif
#ifdef OUTPUT
    require(!(e&1));
    encode6(g);
#endif
    ++buckets[f][s][e];
}
void visit(const Graph &g,const Group& group){
#ifdef AUDIT
    g.audit();
#endif
    ++nodes[g.n];
    if(g.n==splitpoint && (cursor++%modulus)!=uint64_t(part))return;
    if(g.n==target){record(g);return;}
    Group next;
    for(int a=0;a<g.n;a++){
        for(mask t=g.A[a]&~(bit(a+1)-1);t;){
            int c=pop(t);
            mask bd=g.A[a]&g.A[c];
            if((bd&g.sevens) || !group.minimal(-1,a,c)) continue;
#ifdef OUTPUT
            if(g.n+1==target){
                // Old endpoints retain their degree. The two opposite vertices gain one.
                if(g.fours&(bit(a)|bit(c)))continue;
                mask f=g.fours&~bd;
                bool bad=false;
                for(mask u=f;u;)if(g.A[pop(u)]&f){bad=true;break;}
                if(bad)continue;
            }
#endif
            Graph h=g;h.insert(a,c,bd);
            int b=pop(bd),d=lo(bd);
            if(h.accept4(a,c,b,d,group.length==0,next))visit(h,next);
        }
    }
    if(countbits(g.fours)>2)return;
    for(int x=0;x<g.n;++x)if(g.deg(x)==6){
        mask ring=g.A[x];
        for(mask t=ring&~g.sevens;t;){
            int a=pop(t);
            mask n1=ring&g.A[a],u=n1;
            int j=pop(u),k=lo(u);
            mask n2=(g.A[j]|g.A[k])&ring&~bit(a);
            int c=lo(ring&~(n1|n2|bit(a)));
            if(a>c || (g.sevens&bit(c)) || (g.fours&~(bit(a)|bit(c))) || !group.minimal(x,a,c))continue;
            Graph h=g;h.split(x,a,c,bit(j)|(n2&g.A[j]));
            if(h.accept5(x,next))visit(h,next);
        }
    }
}
int main(int argc,char**argv){
    if(argc>1)target=atoi(argv[1]);
    if(argc>2)part=atoi(argv[2]);
    if(argc>3)modulus=atoi(argv[3]);
    if(argc>4)splitpoint=atoi(argv[4]);
    require(6<=target && target<=24 && modulus>0 && part>=0 && part<modulus);
    require(modulus==1 || (6<=splitpoint && splitpoint<target));
    Graph g;g.n=6;g.fours=63;
    for(int i=0;i<6;i++)g.A[i]=63^bit(i)^bit(i^1);
    Group init;
    array<int,6> p={0,1,2,3,4,5};
    while(next_permutation(p.begin(),p.begin()+6)){
        if((p[0]^p[1])==1 && (p[2]^p[3])==1 && (p[4]^p[5])==1)copy_n(p.begin(),6,init.p[init.length++].begin());
    }
    require(init.length==47);
#ifdef OUTPUT
    require(argc==6 && target==24);
    output=fopen(argv[5],"wb");require(output!=nullptr);
#endif
    visit(g,init);
#ifdef OUTPUT
    require(!ferror(output) && fclose(output)==0);
#endif
    printf("d4,d7,neither,e44,e77,both\n");
    for(int f=0;f<=target;++f)for(int s=0;s<=target;++s){
        auto &v=buckets[f][s];
        if(v[0]+v[1]+v[2]+v[3])printf("%d,%d,%llu,%llu,%llu,%llu\n",f,s,(unsigned long long)v[0],(unsigned long long)v[1],(unsigned long long)v[2],(unsigned long long)v[3]);
    }
#ifdef GEOMETRIC
    fprintf(stderr,"Reject path %llu, quadrilateral %llu. Survive %llu\n",
            (unsigned long long)trimmed[0],(unsigned long long)trimmed[1],(unsigned long long)trimmed[2]);
#endif
    for(int i=6;i<=target;i++)fprintf(stderr,"%d %llu\n",i,(unsigned long long)nodes[i]);
    fprintf(stderr,"part %d/%d CPU %.3f\n",part,modulus,clock()/double(CLOCKS_PER_SEC));
}
