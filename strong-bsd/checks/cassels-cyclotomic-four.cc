// Even real and odd imaginary symbol data for the four quadratic branches.
#define main verify_companion_level_two
#include "companion-three.cc"
#undef main
#include <fstream>

static void real_table(Paths& t) {
    std::ifstream in("cassels-period-table.txt");
    require(bool(in),"open");
    int count=0;
    for (int c=1;c<N;c+=32) {
        if (c%5>1 || c%7>1 || c%17>1) continue;
        int g=std::gcd(c,N),q=N/g;
        for (int d=1;d<N;d+=2) if ((d-1)%g==0) {
            int i,j,b;
            require(bool(in>>i>>j>>b) && i==c && j==d,"table index");
            require(t.rounded[q][d%q]==100 && std::abs(b)<=6,"real edge");
            t.rounded[q][d%q]=b;
            ++count;
        }
    }
    require(count==13824,"coverage");
    for (int q=1;q<=N;++q) if (!t.rounded[q].empty())
        for (int j=1;j<q;j+=2)
            require(t.rounded[q][j]!=100 && t.rounded[q][j]==t.rounded[q][q-j],"reflection");
}

static void levels(Paths& paths, int twist, bool odd) {
    auto delta=legendre(D);
    for (int r=1;r<=81;r*=3) {
        int q=3*r, m=q*twist, units=0;
        std::vector<int> slots(q);
        std::vector<int64_t> u(r);
        for (int j=0,x=1;j<r;++j,x=x*4%q) {
            require(!slots[x]&&!slots[q-x],"generator");
            slots[x]=j+1;
            slots[q-x]=odd ? -j-1 : j+1;
        }
        paths.edges=0;
        for (int a=1;a<=m/2;++a) if (a%3 && (twist==1 || a%D)) {
            int v=slots[a%q];
            require(v!=0,"unit");
            int sign=(v>0?1:-1)*(twist==1 ? 1 : delta[a%D]);
            u[std::abs(v)-1]+=2*sign*paths.path(m,a);
            units+=2;
        }
        require(units==2*r*(twist==1 ? 1 : D-1),"count");
        std::cout<<twist*(odd ? -3 : 1)<<' '<<q<<' '<<units<<' '<<paths.edges;
        for (auto x:u) std::cout<<' '<<x;
        std::cout<<'\n';
    }
}

int main() try {
    std::cout.setf(std::ios::unitbuf);
    Paths real,imaginary;
    real_table(real);
    levels(real,1,false);
    levels(real,D,false);
    imaginary.build(coefficients());
    require(imaginary.path(3,1)==4,"period");
    levels(imaginary,1,true);
    levels(imaginary,D,true);
    flint_cleanup();
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
