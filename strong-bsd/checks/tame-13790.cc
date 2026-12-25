// Exact real-symbol data for y^2+xy=x^3+x^2-5273441733x-147399479888563.
// Build with a 64-bit long and FLINT including Arb, as in the companion note.
#include <flint/arb.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
static_assert(sizeof(long)>=8);
constexpr long prec=156, N=13790, a4=-5273441733L, a6=-147399479888563L;
constexpr int limit=270000;
void check(bool ok){ if(!ok) throw std::runtime_error("certificate failed"); }

struct R {
    arb_t v;
    R(long x=0){arb_init(v);arb_set_si(v,x);}
    R(const R& x){arb_init(v);arb_set(v,x.v);}
    R& operator=(const R& x){arb_set(v,x.v);return *this;}
    ~R(){arb_clear(v);}
};
R operator+(const R& x,const R& y){R r;arb_add(r.v,x.v,y.v,prec);return r;}
R operator-(const R& x,const R& y){R r;arb_sub(r.v,x.v,y.v,prec);return r;}
R operator*(const R& x,const R& y){R r;arb_mul(r.v,x.v,y.v,prec);return r;}
R operator/(const R& x,const R& y){R r;arb_div(r.v,x.v,y.v,prec);return r;}
R root(const R& x){R r;arb_sqrt(r.v,x.v,prec);return r;}
R pi(){R r;arb_const_pi(r.v,prec);return r;}
long unique(const R& x){
    fmpz_t z;
    fmpz_init(z);
    check(arb_get_unique_fmpz(z,x.v) && fmpz_fits_si(z));
    long n=fmpz_get_si(z);
    fmpz_clear(z);
    return n;
}
R cubic(const R& x){return (((4*x+5)*x+4*a4)*x+4*a6);}
R period(){
    const R l=R(83852169059573633L)/1000000000000L;
    const R h=R(83852169059573634L)/1000000000000L;
    check(arb_is_negative(cubic(l).v) && arb_is_positive(cubic(h).v));
    R t;arb_union(t.v,l.v,h.v,prec);
    R b=3*t+R(5)/4, d=3*t*t+5*t/2+a4;
    R k=root((1+b/(2*root(d)))/2), mean;
    arb_agm(mean.v,k.v,R(1).v,prec);
    R answer=pi()/(root(root(d))*mean);
    check(arb_is_finite(answer.v));
    return answer;
}
int mod(long a,int p){return int((a%p+p)%p);}
int power(int g,int n,int p){
    int a=1;
    while(n){
        if(n&1) a=mod(long(a)*g,p);
        g=mod(long(g)*g,p);
        n/=2;
    }
    return a;
}
int ap(int p){
    if(p==2) return -1;
    std::vector<int8_t> chi(p,-1);
    chi[0]=0;
    for(int x=1;x<=p/2;++x) chi[mod(long(x)*x,p)]=1;
    int f=mod(4*a6,p), d=mod(9+4*a4,p), dd=34%p, ddd=24%p;
    int a=0;
    for(int x=0;x<p;++x){
        a-=chi[f];
        f+=d;if(f>=p) f-=p;
        d+=dd;if(d>=p) d-=p;
        dd+=ddd;if(dd>=p) dd-=p;
    }
    return a;
}
std::vector<int> coefficients(){
    std::vector<int> lpf(limit+1), a(limit+1);
    a[1]=1;
    for(int p=2;p<=limit;++p) if(!lpf[p])
        for(int j=p;j<=limit;j+=p) if(!lpf[j]) lpf[j]=p;
    for(int n=2;n<=limit;++n){
        int p=lpf[n],m=n/p;
        if(m==1) a[n]=ap(p);
        else a[n]=a[p]*a[m]-((N%p && m%p==0)?p*a[m/p]:0);
        check(-2*n<=a[n] && a[n]<=2*n);
    }
    check(a[5]==-1 && a[7]==-1 && a[197]==1 && a[11]==-1);
    check(18-a[17]==17 && a[13]==6 && a[23]==-1);
    check(power(mod(a[13]*a[13]-4*13,11),5,11)==10);
    for(int l:{3,5,7,11,13,17,19,37,43,67,163}){
        bool found=false;
        for(int q:{3,11,13,17,19}){
            int d=a[q]*a[q]-4*q;
            if(q!=l && power(mod(d,l),(l-1)/2,l)==l-1) found=true;
        }
        check(found);
    }
    return a;
}
// Return twice Re F(a/m) / Omega. Group by residue before taking cosines.
std::vector<long> twice_symbols(int m,const R& omega,const std::vector<int>& a){
    check(std::gcd(m,N)==1);
    std::vector<R> sums(m), cosines(m), t(m);
    R r, x=1;
    arb_exp(r.v,(-2*pi()/(m*root(N))).v,prec);
    for(int k=1;k<=limit;++k){
        x=x*r;
        sums[k%m]=sums[k%m]+x*a[k]/k;
    }
    R error=2*x*r/(1-r);
    for(int k=0;k<m;++k) arb_cos_pi(cosines[k].v,(R(2*k)/m).v,prec);
    for(int i=0;i<m;++i){
        for(int k=0;k<m;++k) t[i]=t[i]+sums[k]*cosines[(k*i)%m];
        arb_add_error(t[i].v,error.v);
    }
    std::vector<long> result(m);
    for(int i=0;i<m;++i) if(std::gcd(i,m)==1){
        int j=0;
        while(j<m && (N*i*j+1)%m) ++j;
        check(j<m);
        result[i]=unique(2*(t[i]+t[j])/omega);
    }
    return result;
}
} // namespace

int main(){
    auto a=coefficients();
    R omega=period();
    std::cout<<"Omega ";arb_printn(omega.v,18,0);std::cout<<'\n';
    check(arb_lt((R(88582108121646646L)/1000000000000000000L/10).v,omega.v));
    check(arb_lt(omega.v,(R(88582108121646650L)/1000000000000000000L/10).v));
    long central=twice_symbols(1,omega,a)[0];
    std::cout<<"2 L / Omega "<<central<<'\n';
    auto eta=twice_symbols(37,omega,a);
    long twist=0;
    for(int j=1;j<=18;++j) twist+=(power(j,18,37)==1?1:-1)*eta[j];
    std::cout<<"calibration "<<twist<<'\n';
    auto u=twice_symbols(121,omega,a);
    std::array<long,11> rows{};
    int h=1;
    for(int j=0;j<55;++j){
        rows[j%11]+=u[h];
        h=h*2%121;
    }
    check(h==120);
    long v=0, mass=0, first=0;
    std::cout<<"cyclotomic coefficients";
    for(int j=0;j<11;++j){
        std::cout<<" "<<rows[j];
        mass+=rows[j];first+=j*rows[j];v+=j*(j-1)/2*rows[j];
    }
    std::cout<<"\nresidues "<<mod(mass,11)<<" "<<mod(first,11)<<" "<<mod(v,11)<<"\n";
    check(central==484 && twist==3900 && power(11,18,37)==1);
    const std::array<long,11> expected={3905,-3090,1902,-1042,-49,-49,-1042,1902,-3090,3905,-4946};
    check(rows==expected && mod(mass,11)==0 && mod(first,11)==0 && mod(v,11)==6);
    auto tame=twice_symbols(23,omega,a);
    mass=first=v=0; h=1;
    std::cout<<"tame coefficients at 23";
    for(int j=0;j<11;++j){
        long x=tame[h];
        std::cout<<" "<<x;
        mass+=x;first+=j*x;v+=j*(j-1)/2*x;
        h=h*5%23;
    }
    check(h==22);
    std::cout<<"\nresidues "<<mod(mass,11)<<" "<<mod(first,11)<<" "<<mod(v,11)<<"\n";
    check(mass==(a[23]-2)*242 && mod(first,11)==0 && mod(v,11)==6);
    check(a[727]==-30);
    auto wide=twice_symbols(727,omega,a);
    std::array<long,121> W{};
    h=1;
    for(int j=0;j<363;++j) {
        W[j%121]+=wide[h];
        h=h*5%727;
    }
    check(h==726);
    mass=first=v=0;
    std::cout<<"tame coefficients at 727";
    for(int j=0;j<121;++j){
        std::cout<<" "<<W[j];mass+=W[j];first+=j*W[j];v+=j*(j-1)/2*W[j];
    }
    std::cout<<"\nresidues "<<mod(mass,11)<<" "<<mod(first,11)<<" "<<mod(v,11)<<"\n";
    check(mass==(a[727]-2)*242 && mod(first,11)==0 && mod(v,11)==3);
}
