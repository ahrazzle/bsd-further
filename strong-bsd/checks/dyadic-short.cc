// g++ -std=c++17 -O3 -Wall -Wextra dyadic-short.cc -o dyadic-short
// Bounds for layers six through eighteen. See dyadic-short.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif

using i64 = int64_t;
using i128 = __int128_t;
constexpr int L = 1 << 24, Y = 8192, N = 389;
constexpr i64 S = 1LL << 42;

i64 floorq(i128 a, i128 b) {
    assert(b > 0);
    i128 t = a/b - (a < 0 && a%b != 0);
    assert(t > -i128(1LL << 62) && t < (1LL << 62));
    return i64(t);
}

i64 ceilq(i128 a, i128 b) { return -floorq(-a,b); }
i64 prod(i64 a, i64 b) { return ceilq(i128(a)*b,S); }

int trace(int p) {
    if(p == N) return 1;
    std::vector<int> q(p,1);
    q[0] = 0;
    for(int x=1; x<p; x++) q[x*x%p] = -1;
    int a = 0;
    for(i64 x=0; x<p; x++)
        a += q[(4*x*x*x + 4*x*x - 8*x + 1 + p)%p];
    assert(a*a < 4*p);
    return a;
}

i64 weight(int p, int a) {
    if(p == N) return 0;
    // Upper bound in steps of 1/10000.
    int k = 0;
    while(k < 10000 && (i64(10000+k)*(10000+k)*p < i64(a)*a*100000000 ||
          i64(10000+2*k)*(10000+2*k)*(4*p-a*a) < i64(4)*p*100000000)) k++;
    return ceilq(k*S,10000);
}

i64 bessel(int h) {
    // K0(159 h/2000) upper bound, h=1,...,512.
    i64 total=0;
    for(int i=0;i<1024;i++) {
        i64 a=S, c=S;
        for(int j=1;j<=6;j++) {
            a=floorq(i128(a)*i*i,128*128*(2*j)*(2*j-1));
            c+=a;
        }
        i64 x=floorq(i128(159)*h*c,2000);
        i64 z=ceilq(i128(S)*S*16384, S*16384+x);
        for(int j=0;j<14;j++) z=prod(z,z);
        total+=z;
    }
    return ceilq(total,128)+1;
}

int main() {
    std::vector<bool> composite(L);
    for(int i=2;i*i<L;i++) if(!composite[i])
        for(int t=i*i;t<L;t+=i) composite[t]=true;
    std::array<i64,Y+1> g{};
    std::vector<i64> coeff(L/2);
    coeff[0]=1;
    i64 euler=S;
    std::array<i64,25> rough{}, maximum{};
    int interval=1;
    for(int p=3;p<L;p+=2) if(!composite[p]) {
        while((1<<interval)<p) interval++;
        int a=0;
        if(p<=Y) {
            a=trace(p);
            g[p]=weight(p,a);
            i64 prev=1, curr=p==N?1:a*a-p, sum=1;
            for(i64 power=p;power<L;power*=p) {
                sum=curr+(p==N?0:(p%4==1?p:-p))*sum;
                for(i64 j=1;j*power<L;j+=2) if(j%p)
                    coeff[j*power/2]=sum*coeff[j/2];
                if(power*p>=L) break;
                i64 next=p==N?1:(a*a-2*p)*curr-i64(p)*p*prev;
                prev=curr;
                curr=next;
            }
        } else rough[interval]+=ceilq((p%4==1?4:2)*S,p);
        if(p%4==1)
            euler=prod(euler,S+ceilq(2*(p<=Y?g[p]:S),p-1));
    }

    // Propagate intervals for F(t) and its derivative in log(t).
    i64 p0=0,p1=0,v0=0,v1=0;
    interval=0;
    for(i64 j=1;j<L;j+=2) {
        while((1<<interval)<j) interval++;
        i128 a=i128(coeff[j/2])*S;
        p0+=floorq(a,j*j);
        p1+=ceilq(a,j*j);
        i64 d=j+1;
        i64 lo=floorq(2*S,d);
        i64 hi=ceilq(2*S,d)+ceilq(2*S,3*i128(d)*(d*d-1));
        v0+=floorq(i128(p0)*(p0<0?hi:lo),S);
        v1+=ceilq(i128(p1)*(p1<0?lo:hi),S);
        maximum[interval]=std::max({maximum[interval],v1,-v0});
    }
    for(int j=1;j<=24;j++) maximum[j]=std::max(maximum[j],maximum[j-1]);
    assert(euler<3*S && maximum[24]<30*S);
    i64 diag=maximum[24];
    for(int j=14;j<=24;j++) {
        assert(rough[j]<10*S);
        diag+=prod(rough[j],maximum[25-j]);
    }
    // Four times the full majorant plus a tail allowance.
    diag=4*diag+S;
    assert(diag<124*S);

    // Primitive opposite-parity count for the small cutoffs.
    std::array<int,1025> r{};
    for(int x=1;x<=32;x++) for(int y=0;x*x+y*y<=1024;y++) {
        int a=x,b=y;
        while(b) { int z=a%b; a=b; b=z; }
        if(a==1 && (x+y)%2) r[x*x+y*y]++;
    }
    for(int t=1;t<=1024;t++) {
        r[t]+=r[t-1];
        assert(5*r[t]<=2*t+5);
    }

    i64 main=0, error=0, tail=1;
    for(int h=256;h>=1;h--) {
        i64 A=S, C=S;
        for(int p=3;p<=h;p+=2) if(!composite[p] && h%p==0) {
            i64 b=0;
            for(int power=p;h%power==0;power*=p)
                b+=ceilq(2*S,power);
            A=prod(A,S+b);
            if(p%4==3) C=prod(C,S+prod(g[p],b));
        }
        assert(A<300*S && C<300*S);
        i64 v=bessel(h), z=bessel(2*h);
        tail+=ceilq(z,h);
        main+=prod(C,ceilq(i128(v)*v,2*S));
        error+=prod(A,ceilq(2*(z+tail),5)+ceilq(z,32));
        assert(main<11*S && error<8*S);
    }
    i64 off=8*(prod(main,euler)+error)+2*S;
    assert(5*(diag+off)<2062*S);
    for(auto [label,v]:std::vector<std::pair<const char*,i64>>{
            {"Euler",euler},{"diagonal",diag},{"main",main},{"error",error},
            {"off diagonal",off},{"total",diag+off}})
        std::cout << label << " < " << ceilq(i128(1000)*v,S)+1 << "/1000\n";
}
