// Same certified imaginary edges, at consecutive levels of the minus branch.
#define main verify_companion_level_two
#include "companion-three.cc"
#undef main

int main() try {
    Paths paths;
    paths.build(coefficients());
    require(paths.path(3,1)==4,"period");
    auto delta=legendre(D);
    for (int r=1;r<=81;r*=3) {
        int q=3*r, m=q*D, units=0;
        std::vector<int> slots(q);
        std::vector<int64_t> u(r);
        for (int j=0,x=1;j<r;++j,x=x*4%q) {
            require(!slots[x]&&!slots[q-x],"generator");
            slots[x]=j+1;
            slots[q-x]=-j-1;
        }
        paths.edges=0;
        for (int a=1;a<=m/2;++a) if (a%3 && a%D) {
            int v=slots[a%q];
            require(v!=0,"unit");
            u[std::abs(v)-1]+=2*(v>0?1:-1)*delta[a%D]*paths.path(m,a);
            units+=2;
        }
        require(units==2*r*(D-1),"count");
        std::cout<<q<<' '<<units<<' '<<paths.edges;
        for (auto z:u) std::cout<<' '<<z;
        std::cout<<'\n';
    }
    flint_cleanup();
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
