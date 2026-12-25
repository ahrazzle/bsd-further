// g++ -std=c++20 -O3 -Wall -Wextra dyadic-eighth.cc -lflint -lgmp -lmpfr -o dyadic-eighth
#define main dyadic_quartic_main
#include "dyadic-quartic.cc"
#undef main
#include <bit>
#include <array>
#include <algorithm>
#include <cmath>

namespace eighth {
using I = int64_t;
constexpr int limit=1<<23, last=1<<27, start=1<<16, width=512, outer=4096, cols=32;
std::vector<int16_t> factor(last/2);
std::vector<bool> unknown(last/2);

int root(int v) {
    int r=int(std::sqrt(v));
    while(I(r)*r>v) --r;
    while(I(r+1)*(r+1)<=v) ++r;
    return r;
}

struct Pt {int x,y,z;};
struct Curve {
    int p,A;
    int red(I x) const { return int(x%p); }
    int prod(I x,I y) const { return red(x*y); }
    int sq(I x) const { return prod(x,x); }
    int power(int x,int e) const {
        int y=1;
        for(;e;e>>=1,x=sq(x)) if(e&1) y=prod(x,y);
        return y;
    }
    Pt twice(Pt P) const {
        if(!P.z || !P.y) return {0,1,0};
        const int v=sq(P.y),m=red(3*sq(P.x)+prod(A,sq(sq(P.z))));
        const int s=prod(4*P.x,v),x=red(sq(m)-2*s);
        return {x,red(prod(m,s-x)-8*sq(v)),prod(2*P.y,P.z)};
    }
    Pt add(Pt P,Pt Q) const {
        if(!P.z) return Q;
        const int z=sq(P.z),h=red(prod(Q.x,z)-P.x);
        const int r=red(prod(Q.y,prod(z,P.z))-P.y);
        if(!h) return r ? Pt{0,1,0} : twice(P);
        const int hh=sq(h),t=prod(P.x,hh),v=prod(h,hh);
        const int x=red(sq(r)-2*t-v);
        return {x,red(prod(r,t-x)-prod(P.y,v)),prod(h,P.z)};
    }
    bool kills(int n,Pt Q) const {
        Pt P=Q;
        for(int i=int(std::bit_width(unsigned(n)))-2;i>=0;--i) {
            P=twice(P);
            if((n>>i)&1) P=add(P,Q);
        }
        return !P.z;
    }
};

std::vector<int> primes_of(int n) {
    std::vector<int> f;
    if(!(n&1)) {f.push_back(2);while(!(n&1)) n/=2;}
    while(n>1) {
        int p=factor[n/2];
        if(!p) p=n;
        f.push_back(p);
        do { n/=p; } while(n%p==0);
    }
    std::reverse(f.begin(),f.end());
    return f;
}

bool certify(int p,int a) {
    require(I(a)*a<=4*p,"Hasse range");
    if(p<1000) return false;
    Curve E{p,0};
    for(int x=0;x<12;x++) {
        int t=E.red(4*x*x*x+4*x*x-8*x+1);
        if(!t) continue;
        int c=E.power(t,(p-1)/2);
        if(c==p-1) c=-1;
        require(c==1 || c==-1,"character");
        int n=p+1-c*a;
        E.A=E.prod(-3024,E.sq(t));
        Pt P{E.prod(36*x+12,t),E.prod(108,E.sq(t)),1};
        require(!E.red(E.sq(P.y)-E.prod(P.x,E.sq(P.x))-E.prod(E.A,P.x)
                      -E.prod(46224,E.prod(t,E.sq(t)))),"twist point");
        require(E.kills(n,P),"wrong order");
        I order=1;
        for(int q:primes_of(n)) if(!E.kills(n/q,P)) {
            int m=n;
            do { order*=q; m/=q; } while(m%q==0);
            if(order*order>16*p) return true;
        }
    }
    return false;
}

std::vector<int> coefficients() {
    for(int p=3;p<=last/p;p+=2) if(!factor[p/2])
        for(int k=p*p;k<=last;k+=2*p)
            if(!factor[k/2]) factor[k/2]=int16_t(p);
    std::vector<int> a(last/2);
    a[0]=1;
    int count=0, direct=0;
    for(int n=3;n<=last;n+=2) {
        int p=factor[n/2];
        if(p) {
            int u=n/p;
            unknown[n/2]=unknown[u/2];
            I v=I(a[u/2])*a[p/2];
            if(u%p==0 && p!=N) v-=I(p)*a[(u/p)/2];
            require(std::abs(v)<=I(4)*n,"coefficient bound");
            a[n/2]=int(v);
        } else if(n<=8192 || (n%4==3 && n<=last/n)) {
            a[n/2]=trace(n);
        } else if(n%4==1) {
            if(n<=limit) {
                int check,v;
                std::cin>>check>>v;
                require(std::cin && check==n,"prime input");
                ++count;
                if(!certify(n,v)) {
                    require(trace(n)==v,"direct trace");
                    ++direct;
                }
                a[n/2]=v;
            } else {
                a[n/2]=root(4*n);
                unknown[n/2]=true;
            }
        }
    }
    require(count==281402 && direct==12,"trace count");
    std::cin>>std::ws;
    require(std::cin.eof(),"unexpected trailing data");
    require(a[3/2]==-2 && a[N/2]==1,"small coefficients");
    std::cout<<count<<" supplied traces, "<<direct<<" direct verifications\n";
    return a;
}

struct Sum {
    I a=0,pos=0,neg=0;
    void add(I c,int shift) {
        a+=c;
        if(c>0) pos+=shift*c;
        else neg-=shift*c;
    }
};
using Row=std::array<Sum,cols>;
using Balls=std::array<Ball,cols>;
constexpr int middle=start+(limit-start)/width, blocks=middle+(last-limit)/outer;
std::vector<Row> partial(blocks);
std::array<Row,363> tail{};

void moments(const std::vector<int>& a) {
    std::array<int,256> inv{},index{};
    index.fill(-1);
    for(int i=1;i<256;i+=2) for(int j=1;j<256;j+=2) if(i*j%256==1) inv[i]=j;
    int s=0,r=(256-10)*inv[17]%256;
    for(int j=0;j<128;j++) {
        require(index[s]<0,"slope generator");
        index[s]=j;
        s=(s+r)*inv[(1+256*256-s*r)%256]%256;
    }
    require(s==0,"slope order");
    for(int x=1;x*x<=last;x+=2) for(int y=0;x*x+y*y<=last;y+=2) {
        int u=x*x+y*y;
        int h=index[y*inv[x%256]%256];
        require(h>=0,"slope");
        h=std::min(h,128-h);
        if(h==32 || !a[u/2]) continue;
        int sign=h>32 ? -1 : 1;
        h=std::min(h,64-h);
        if(!h && y) sign*=2;
        for(int d=1;d*d<=last/u;d+=2) if(d%N) {
            int n=d*d*u;
            I c=I(sign)*a[u/2]*(d%4==1 ? d : -d);
            if(n<start) partial[n][h].add(c,0);
            else if(n<=limit) partial[start+(n-start)/width][h].add(c,n%width);
            else if(unknown[u/2]) tail[root(n)/32][h].add(std::abs(c),0);
            else partial[middle+(n-limit)/outer][h].add(c,n%outer);
        }
    }
}

struct Kernel {
    Ball scale,z,nu;
    Kernel() {
        arb_const_pi(scale.v,prec);
        arb_div_ui(scale.v,scale.v,128,prec);
        arb_sqrt_ui(z.v,N,prec);
        arb_div(scale.v,scale.v,z.v,prec);
    }
    void eval(Ball& k,int n) {
        arb_sqrt_ui(z.v,n,prec);
        arb_mul(z.v,z.v,scale.v,prec);
        arb_hypgeom_bessel_k(k.v,nu.v,z.v,prec);
        arb_mul_ui(k.v,k.v,4,prec);
        arb_div_ui(k.v,k.v,n,prec);
    }
};

void evaluate(Balls& total,Balls& error) {
    Kernel kernel;
    Ball before,at,after,slope,left,right;
    for(int i=1;i<blocks;i++) {
        const Row& row=partial[i];
        if(i<start) {
            if(std::none_of(row.begin(),row.end(),[](Sum v){return v.a!=0;})) continue;
            kernel.eval(at,i);
        } else {
            int grain=i<middle ? width : outer;
            int n=i<middle ? start+width*(i-start) : limit+outer*(i-middle);
            if(i==start || i==middle) {
                kernel.eval(before,n-grain);
                kernel.eval(at,n);
            }
            kernel.eval(after,n+grain);
            arb_sub(left.v,at.v,before.v,prec);
            arb_sub(right.v,after.v,at.v,prec);
            arb_union(slope.v,left.v,right.v,prec);
            arb_div_ui(slope.v,slope.v,grain,prec);
        }
        for(int j=0;j<cols;j++) {
            Sum z=row[j];
            arb_addmul_si(total[j].v,at.v,z.a,prec);
            if(i>=start) {
                arb_addmul_si(total[j].v,slope.v,z.pos,prec);
                arb_addmul_si(total[j].v,slope.v,-z.neg,prec);
            }
        }
        if(i>=start) {
            arb_swap(before.v,at.v);
            arb_swap(at.v,after.v);
        }
    }
    for(int i=root(limit)/32;i<363;i++) {
        kernel.eval(at,1024*i*i);
        for(int j=0;j<cols;j++) arb_addmul_si(error[j].v,at.v,tail[i][j].a,prec);
    }
}

template<size_t n>
void geometric(const Balls& values,std::array<int,n> weights,int bound) {
    Ball v,p,c,t,angle,s,z;
    arb_one(p.v);
    for(int i=0;i<cols;i++) {
        int j=i%(2*n);
        arb_mul_ui(p.v,p.v,weights[std::min(j,int(2*n-1-j))],prec);
    }
    for(int h=0;h<cols;h++) {
        arb_zero(c.v);
        for(int i=0;i<cols;i++) {
            int j=i%(2*n);
            arb_set_ui(angle.v,(2*i+1)*h);
            arb_div_ui(angle.v,angle.v,64,prec);
            arb_cos_pi(t.v,angle.v,prec);
            arb_addmul_si(c.v,t.v,weights[std::min(j,int(2*n-1-j))],prec);
        }
        if(h) arb_mul_ui(c.v,c.v,2,prec);
        arb_addmul(v.v,c.v,values[h].v,prec);
    }
    arb_div_ui(v.v,v.v,cols,prec);
    arb_root_ui(s.v,p.v,cols,prec);
    arb_div(z.v,v.v,s.v,prec);
    std::cout<<n<<" grouped GM upper estimate ";
    arb_printn(z.v,10,0);
    std::cout<<"\n";
    arb_set_ui(t.v,bound);
    arb_div_ui(t.v,t.v,100,prec);
    require(arb_lt(z.v,t.v),"weighted geometric mean");
    std::cout<<"verified strict upper bound "<<bound<<"/100\n";
}

// Hyperbola bound in one slope modulo 128, at n <= 2^28.
void slope_bound() {
    constexpr int r=1<<14;
    std::array<int,r+1> norms{};
    for(int x=1;x*x<=r;x+=2) for(int y=0;x*x+y*y<=r;y+=2)
        norms[x*x+y*y]+=y ? 2 : 1;
    I count=0;
    for(int d=1;d<=r;d+=2) for(int c=d;c<=r;c+=2*d)
        for(int h=1;c*h<=r;h+=2) if(norms[h]) {
            int t=root(r*r/(c*c*h));
            count+=I(2)*norms[h]*((t+1)/2)*(1+t/64);
        }
    require(count==28939102,"slope bound");
}

int run() {
    slope_bound();
    moments(coefficients());
    Balls total,error;
    evaluate(total,error);
    Ball far;
    arb_one(far.v);
    arb_div_ui(far.v,far.v,250,prec);
    for(int h=0;h<cols;h++) {
        std::cout<<"moment "<<h<<" ";
        arb_printn(total[h].v,10,0);
        std::cout<<" tail ";
        arb_printn(error[h].v,8,0);
        std::cout<<"\n";
        arb_add_error(total[h].v,error[h].v);
        arb_add_error(total[h].v,far.v);
    }
    geometric<1>(total,{1},3349);
    geometric<8>(total,{146,96,78,116,68,89,86,76},3268);
    geometric<16>(total,{442,53,98,225,64,71,243,157,50,51,124,73,78,67,468,89},2748);
    geometric<32>(total,{409,29,54,196,36,88,197,667,327,315,495,417,58,302,401,255,56,569,37,121,38,70,28,27,86,391,64,274,331,410,210,514},2010);
    return 0;
}
}

int main() try {
    int result=eighth::run();
    flint_cleanup();
    return result;
} catch(const std::exception &e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
