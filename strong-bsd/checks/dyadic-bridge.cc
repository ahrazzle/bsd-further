// g++ -std=c++17 -O3 -Wall -Wextra dyadic-bridge.cc -o dyadic-bridge
// Supplementary Euler product estimates in dyadic-bridge.md.
#include <algorithm>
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
constexpr int L = 1 << 26, Y = 8192, N = 389;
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


int main() {
    std::vector<bool> composite(L);
    for(int i=2;i*i<L;i++) if(!composite[i])
        for(int t=i*i;t<L;t+=i) composite[t]=true;
    i64 split=S, rough=S, small=S, absolute=S;
    for(int p=3;p<L;p+=2) if(!composite[p]) {
        if(p>Y) {
            if(p%4==1) split+=ceilq(2*S,p);
            rough+=ceilq((p%4==1?4:2)*S,p);
            continue;
        }
        int a=trace(p);
        if(p%4==1) small=prod(small,S+ceilq(2*weight(p,a),p-1));
        i64 u=i64(p)*p;
        i64 h=p==N?0:(p%4==1?p:-p);
        i64 c=p==N?1:a*a-p;
        i64 b1=c+h;
        i64 b2=(p==N?1:(a*a-2*p)*c-u)+h*b1;
        absolute=prod(absolute,S+ceilq(i128(std::abs(b1))*S,u)
            +ceilq(i128(std::abs(b2))*S,u*u)+ceilq(i128(48)*S,u*p));
        assert(absolute<500*S && small<3*S);
    }
    assert(split<2*S && rough<4*S);
    i64 m=prod(small,split), b=prod(absolute,rough);
    std::cout << "main factor < " << ceilq(1000*m,S)+1 << "/1000\n"
              << "absolute factor < " << ceilq(b,S)+1 << '\n';
    assert(1000*m<2385*S && b<101*S);
}
