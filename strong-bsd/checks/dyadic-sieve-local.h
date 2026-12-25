// Local arithmetic for the degree-64 CM divisibility test at 389.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace local389 {
using U = std::uint64_t;
using W = __uint128_t;
using S = std::int64_t;
using I = __int128_t;
void need(bool v, const char *msg) {
    if(!v) throw std::runtime_error(msg);
}

thread_local U p, modulus, inverse64, r2, id, half;
inline U plus(U x,U y) {
    return x>=modulus-y ? x-(modulus-y) : x+y;
}
inline U sub(U x,U y) {
    return x>=y ? x-y : modulus-(y-x);
}
inline U negative(U x) { return x ? modulus-x : 0; }
inline U product(U x,U y) {
    W v=W(x)*y;
    return sub(U(v>>64),U((W(U(v)*inverse64)*modulus)>>64));
}
inline U scalar(S a) {
    U z=U(a<0?-a:a);
    z=product(z%modulus,r2);
    return a<0?negative(z):z;
}
inline U power(U a,U n) {
    U v=id;
    for(;n;n>>=1,a=product(a,a))
        if(n&1) v=product(v,a);
    return v;
}
void setup(U prime) {
    need(prime>=31 && prime<3633047000ULL && prime%2,"prime range");
    p=prime;
    modulus=p*p;
    inverse64=1;
    for(int i=0;i<6;i++) inverse64*=2-modulus*inverse64;
    id=(-modulus)%modulus;
    r2=W(id)*id%modulus;
    half=(U(1)<<63)%modulus;
    need(inverse64*modulus==1 && plus(half,half)==id && product(id,id)==id,
         "Montgomery constants");
}
U reciprocal(U a) {
    U x=power(a,p-2);
    return product(x,sub(plus(id,id),product(x,a)));
}

template<int n> struct A {
    std::array<U,n> x{};
    U& operator[](int i) { return x[i]; }
    U operator[](int i) const { return x[i]; }
    bool operator==(const A& b) const = default;
};
using Oct=A<8>;
using Lower=A<16>;
using Full=A<32>;
template<int n> A<n> value(S b) {
    A<n> a;
    a[0]=scalar(b);
    return a;
}
template<int n> A<n> variable(int i) {
    A<n> a;
    a[i]=id;
    return a;
}
template<int n> A<n> list(const std::array<int,n>& v) {
    A<n> a;
    for(int i=0;i<n;i++) a[i]=scalar(v[i]);
    return a;
}
template<int n> A<n> operator+(const A<n>& a,const A<n>& b) {
    A<n> c;
    for(int i=0;i<n;i++) c[i]=plus(a[i],b[i]);
    return c;
}
template<int n> A<n> operator-(const A<n>& a,const A<n>& b) {
    A<n> c;
    for(int i=0;i<n;i++) c[i]=sub(a[i],b[i]);
    return c;
}
template<int n> A<n> operator-(const A<n>& a) {
    A<n> c;
    for(int i=0;i<n;i++) c[i]=negative(a[i]);
    return c;
}
template<int n> A<n> operator*(const A<n>& a,U b) {
    A<n> c;
    for(int i=0;i<n;i++) c[i]=product(a[i],b);
    return c;
}
template<int n> A<n/2> part(const A<n>& a,int h) {
    A<n/2> c;
    std::copy_n(a.x.begin()+h*(n/2),n/2,c.x.begin());
    return c;
}
template<int n> A<n*2> join(const A<n>& a,const A<n>& b) {
    A<n*2> c;
    std::copy_n(a.x.begin(),n,c.x.begin());
    std::copy_n(b.x.begin(),n,c.x.begin()+n);
    return c;
}

template<int j> Oct shift(const Oct& a) {
    Oct c;
    for(int k=0;k<8;k++) c[(k+j)%8] = (k+j<8?a[k]:negative(plus(a[k],a[k])));
    return c;
}
inline Oct alpha_times(const Oct& a) {
    return shift<7>(a)-shift<5>(a)+shift<1>(a);
}
inline Oct unit6_times(const Oct& a) {
    return a+shift<2>(a+a)+shift<7>(a);
}
inline Lower gamma6_times(const Lower& a) {
    return join(alpha_times(unit6_times(part(a,1))),unit6_times(part(a,0)));
}

template<bool square> Oct octproduct(const Oct& a,const Oct& b) {
    U z[15]={};
    for(int i=0;i<8;i++) {
        if constexpr(square) {
            z[2*i]=plus(z[2*i],product(a[i],a[i]));
            for(int j=i+1;j<8;j++) {
                U q=product(a[i],a[j]);
                z[i+j]=plus(z[i+j],plus(q,q));
            }
        } else {
            for(int j=0;j<8;j++) z[i+j]=plus(z[i+j],product(a[i],b[j]));
        }
    }
    Oct c;
    for(int k=0;k<7;k++) c[k]=sub(z[k],plus(z[k+8],z[k+8]));
    c[7]=z[7];
    return c;
}
inline Oct operator*(const Oct& a,const Oct& b) { return octproduct<false>(a,b); }
inline Oct sq(const Oct& a) { return octproduct<true>(a,a); }
inline Oct red(const Oct& a) { return alpha_times(a); }
inline Lower red(const Lower& a) { return gamma6_times(a); }

template<int n> requires(n==16 || n==32)
A<n> operator*(const A<n>& a,const A<n>& b) {
    auto x=part(a,0), y=part(a,1), w=part(b,0), z=part(b,1);
    auto q=x*w, r=y*z;
    return join(q+red(r),(x+y)*(w+z)-q-r);
}
template<int n> requires(n==16 || n==32)
A<n> sq(const A<n>& a) {
    auto x=part(a,0), y=part(a,1), xy=x*y;
    return join(sq(x)+red(sq(y)),xy+xy);
}
template<int n> A<n> powr(A<n> a,U k) {
    auto c=value<n>(1);
    for(;k;k>>=1,a=sq(a)) if(k&1) c=c*a;
    return c;
}
inline Oct inv(Oct a) {
    Oct r=value<8>(1);
    for(int j:{1,2,4}) {
        Oct b=a;
        for(int i=0;i<8;i++) if(i&j) b[i]=negative(b[i]);
        r=r*b;
        a=a*b;
    }
    return r*reciprocal(a[0]);
}
template<int n> requires(n==16 || n==32)
A<n> inv(const A<n>& a) {
    auto x=part(a,0), y=part(a,1);
    auto d=inv(sq(x)-red(sq(y)));
    return join(x*d,-(y*d));
}

constexpr std::array<int,16> u7{1,0,-1,1,0,1,-1,2,0,-2,2,-2,2,-2,2,-1};
constexpr std::array<int,32> numerator{
    -86,99,69,181,38,42,85,18,82,53,134,-70,24,-45,10,-26,
    -120,9,-92,-185,92,-65,-60,103,9,-24,109,65,-38,99,55,-90};
constexpr std::array<int,32> denominator{
    -156,108,-10,36,-22,-46,2,4,12,-150,-18,-146,-38,40,40,62,
    -8,60,-74,84,266,-134,-36,114,-40,-166,-92,-72,-50,10,44,34};
constexpr std::array<int,32> ordinate{
    -1360012,1627536,-1362852,1072620,-541620,245588,303544,-517880,
    -3038340,2436208,-1505896,790616,131764,-953772,1280718,-1538808,
    -139224,126768,-146556,-167764,248212,-197592,127720,6864,
    -21516,-152188,351620,-212404,348192,-224578,145148,-157826};

struct Frobenius {
    std::array<Oct,8> t;
    Oct w;
    Lower v;
    Full b;

    Oct operator()(const Oct& a) const {
        Oct s;
        for(int j=0;j<8;j++) if(a[j]) s=s+t[j]*a[j];
        return s;
    }
    Lower operator()(const Lower& a) const {
        return join((*this)(part(a,0)),w*(*this)(part(a,1)));
    }
    Full operator()(const Full& a) const {
        return join((*this)(part(a,0)),v*(*this)(part(a,1)));
    }
    explicit Frobenius(const Full& gamma) {
        // Lift p-th powering across the four simple radical equations.
        t[0]=value<8>(1);
        auto r=powr(variable<8>(1),p);
        auto u=sq(sq(sq(r)));
        r=r-(r*(u+value<8>(2))*inv(u))*product(product(half,half),half);
        need(sq(sq(sq(r)))==value<8>(-2),"t lift");
        for(int j=1;j<8;j++) t[j]=t[j-1]*r;
        auto alpha=alpha_times(t[0]);
        w=powr(alpha,(p-1)/2);
        w=(w+(*this)(alpha)*inv(w*alpha))*half;
        need(sq(w)*alpha==(*this)(alpha),"w lift");
        auto beta=gamma6_times(value<16>(1));
        v=powr(beta,(p-1)/2);
        v=(v+(*this)(beta)*inv(v*beta))*half;
        need(sq(v)*beta==(*this)(beta),"v lift");
        b=powr(gamma,(p-1)/2);
        b=(b+(*this)(gamma)*inv(b*gamma))*half;
        need(sq(b)*gamma==(*this)(gamma),"b lift");
    }
};

struct Point { Full x,y,z; };
inline Point opposite(const Point& a) {return {a.x,-a.y,a.z};}
inline Point twice(const Point& a,const Full& coeff) {
    auto y2=sq(a.y), y4=sq(y2);
    auto r=a.x*y2;
    r=r+r;
    r=r+r;
    auto u=sq(a.x);
    auto t=u+u+u+coeff*sq(sq(a.z));
    auto x=sq(t)-r-r;
    y4=y4+y4;
    y4=y4+y4;
    return {x,t*(r-x)-y4-y4,(a.y+a.y)*a.z};
}
inline Point add(const Point& a,const Point& b) {
    auto az=sq(a.z), bz=sq(b.z), u=a.x*bz, v=a.y*(bz*b.z);
    auto h=b.x*az-u, r=b.y*(az*a.z)-v, h2=sq(h), h3=h*h2;
    auto f=u*h2;
    auto x=sq(r)-h3-f-f;
    return {x,r*(f-x)-v*h3,h*(a.z*b.z)};
}
inline Point image(const Point& a,const Frobenius& f) {
    return {f(a.x),f(a.y),f.b*f(a.z)};
}

Point relation(const Point& a, const Frobenius& f, const Full& coeff,S ap) {
    // Compute p P - a_p Phi(P) + Phi^2(P).
    if(f.b==value<32>(1) || f.b==value<32>(-1)) {
        need(f(a.x)==a.x && f(a.z)==a.z && f(a.y)==a.y,"scalar action");
        U m=U(S(p)+1-(f.b==value<32>(1)?ap:-ap));
        Point q=a;
        for(int bit=int(std::bit_width(m))-2;bit>=0;--bit) {
            q=twice(q,coeff);
            if((m>>bit)&1) q=add(q,a);
        }
        return q;
    }
    Point b=image(a,f), e=image(b,f);
    bool order_four=f(f.b)*f.b==value<32>(-1);
    if(order_four)
        need(e.x==a.x && e.y==a.y && e.z==-a.z,"order-four action");
    if(ap>0) b=opposite(b);
    U n=U(std::abs(ap));
    Point sum=add(a,b), q=a;
    U m=order_four?p-1:p;
    int k=int(std::bit_width(m))-1;
    need(n<(U(1)<<k),"top bit");
    for(int bit=k-1;bit>=0;--bit) {
        q=twice(q,coeff);
        unsigned mask=((m>>bit)&1)+2*((n>>bit)&1);
        if(mask) q=add(q,mask==1?a:mask==2?b:sum);
    }
    return order_four?q:add(q,e);
}


// A second addition law for cases where an intermediate Jacobian
// addition degenerates in at least one residue component.
Point ordinary(const Point& a) {
    return {a.x*a.z,a.y,a.z*sq(a.z)};
}
Point complete_sum(const Point& a,const Point& b,const Full& A0,const Full& B3) {
    auto xx=a.x*b.x, xy=a.x*b.y+a.y*b.x, xz=a.x*b.z+a.z*b.x;
    auto yy=a.y*b.y, yz=a.y*b.z+a.z*b.y, zz=a.z*b.z;
    auto t=A0*xz+B3*zz, u=xx+xx+xx+A0*zz;
    auto v=A0*(xx-A0*zz)+B3*xz;
    return {xy*(yy-t)-yz*v, (yy-t)*(yy+t)+u*v, yz*(yy+t)+xy*u};
}
Point alternate(const Point& a,const Frobenius& f,const Full& A0,
                const Full& B3,S ap) {
    auto step=[&](const Point& x,const Point& y) {
        return complete_sum(x,y,A0,B3);
    };
    auto multiple=[&](Point x,U m) {
        Point y=x;
        for(int k=int(std::bit_width(m))-2;k>=0;k--) {
            y=step(y,y);
            if((m>>k)&1) y=step(y,x);
        }
        return y;
    };
    Point b=image(a,f), c=image(b,f);
    auto y=multiple(ordinary(a),p);
    if(ap) y=step(y,multiple(ordinary(ap>0?opposite(b):b),U(std::abs(ap))));
    return step(y,ordinary(c));
}

#include "dyadic-sieve-matrix.inc"
using Vector=std::array<U,32>;
Vector act(const Vector& x) {
    Vector y{};
    for(int j=0;j<32;j++) {
        S s=0;
        int l=j<16?0:16;
        for(int i=l;i<l+16;i++)
            s+=S(x[i])*rotation[i][j];
        s%=S(p);
        y[j]=U(s<0?s+S(p):s);
    }
    return y;
}
U power_mod(U a,U k) {
    U v=1;
    for(;k;k>>=1,a=a*a%p) if(k&1) v=v*a%p;
    return v;
}
int dimension(const Vector& a) {
    Vector x=a;
    Vector pivots[32]{};
    for(int n=0;n<16;n++) {
        Vector v=x;
        int j=0;
        for(;j<32;++j) {
            if(!v[j]) continue;
            if(!pivots[j][j]) {
                U inv=power_mod(v[j],p-2);
                for(int k=j;k<32;k++) pivots[j][k]=v[k]*inv%p;
                break;
            }
            U c=v[j];
            for(int k=j;k<32;k++) v[k]=(v[k]+c*(p-pivots[j][k]))%p;
        }
        if(j==32) return n;
        x=act(x);
    }
    return 16;
}

int local_test(S ap,bool second=false) {
    auto gamma=join(Lower{},list<16>(u7));
    auto g2=sq(gamma);
    auto coeff=g2*scalar(-3024);
    auto v=list<32>(denominator);
    Point a{gamma*(v*(list<32>(numerator)*scalar(36)+v*scalar(12))),
            g2*(v*list<32>(ordinate))*scalar(108),v};
    Frobenius f(gamma);
    Point r=second?alternate(a,f,coeff,(g2*gamma)*scalar(3*46224),ap):relation(a,f,coeff,ap);
    auto yinv=inv(r.y);
    if(yinv*r.y!=value<32>(1)) return -1;
    for(U z:r.z.x) need(z%p==0,"Frobenius relation");
    auto b=(second?r.x:r.x*r.z)*yinv;
    Vector x{};
    for(int j=0;j<32;j++) x[j]=b[j]/p;
    return dimension(x);
}
} // namespace local389
