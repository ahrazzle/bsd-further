// Quadratic moments of real modular symbols at primes admitting characters
// of order 11^n. Reuse the signed period array with wide path arithmetic.
#define main prime_selmer_driver
#include "prime-selmer.cc"
#undef main

namespace {
using I=int64_t;
I wide_symbol(I a,I q,const Periods& periods) {
    I x=q,y=a;
    int prev=0,last=1;
    I sum=0;
    while (y) {
        I b=prev ? 2*((std::abs(x)+std::abs(y))/(2*std::abs(y))) : 2*(x/(2*y))+1;
        if ((x<0)!=(y<0)) b=-b;
        int next=int((b*last+prev)%N);
        if (next<0) next+=N;
        auto r=periods.row[next];
        sum+=r.entry[r.inv*last%r.modulus];
        I z=x-b*y;
        require(std::abs(z)<std::abs(y),"Euclidean step");
        prev=last;last=next;x=y;y=z;
    }
    require(std::abs(x)==1 && (last==q%N || last==N-q%N),"path");
    return sum;
}
struct Case { I q; int g,n; };
constexpr Case tests[]={
    {23,5,1},{1453,2,2},{2663,5,3},{673487,5,4},{2898919,6,5},
    {21258733,5,6},{1286153287,3,8},{4715895383,5,9}
};
void calculate(Case data,const Periods& form) {
    auto [q,g,n]=data;
    I m=1;for (int i=0;i<n;++i) m*=11;
    require((q-1)%(2*m)==0,"order");
    std::array<I,4> z{},label{{-1,-1,-1,-1}};
    I input;
    require(bool(std::cin>>input) && input==q,"prime order");
    for (I& v:z) require(bool(std::cin>>v) && 0<v && v<q,"torus entry");
    I a=1,mass=0,s=0,h=0;
    for (I j=0;j<(q-1)/2;++j) {
        I r=a>q/2?q-a:a;
        I value=wide_symbol(r,q,form);
        mass+=value;
        I u=j%m;
        s=(s+u*value)%m;
        // u^2 fits in a signed 64-bit word for n <= 9.
        h=(h+(u*u%m)*value)%m;
        for (int i=0;i<4;++i) if (z[i]==a || z[i]==q-a) label[i]=u;
        a=a*g%q;
    }
    require(a==q-1 && !mass && !s,"symmetry or low coefficients");
    std::cout<<n<<" "<<q<<" "<<g<<" "<<m<<" "<<(h+m)%m;
    for (I t:label) {require(t>=0,"entry");std::cout<<" "<<t;}
    std::cout<<std::endl;
}
}
int main(int argc,char** argv) try {
    int start=1,stop=6;
    if (argc==3) {
        auto parse=[](std::string_view v) {
            require(v.size()==1 && v[0]>='1' && v[0]<='9',"expected one digit");
            return int(v[0]-'0');
        };
        start=parse(argv[1]); stop=parse(argv[2]);
    } else require(argc==1,"optional first and last precision");
    require(start<=stop,"range");
    Periods form;
    int count=0;
    for (auto t:tests) if (t.n>=start && t.n<=stop) { calculate(t,form); ++count; }
    require(count>0,"no input for this range");
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
