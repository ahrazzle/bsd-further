// Exact integral paths, conditional on cassels-period-proof.md.
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int N = 19040;
void need(bool b, const char* why) { if (!b) throw std::runtime_error(why); }
struct Row {
    int width, inv;
    const int8_t* data;
};
struct Table {
    std::vector<std::vector<int8_t>> table;
    std::array<Row,N> row{};
    explicit Table(const char* file) : table(N+1) {
        std::ifstream input(file);
        need(input.good(), "table open");
        int count = 0;
        for (int c = 1; c < N; c += 32) {
            if ((c%5)>1 || (c%7)>1 || (c%17)>1) continue;
            int g = std::gcd(c,N), Q=N/g;
            table[Q].assign(Q,100);
            for (int d=1; d<N; d+=2) if ((d-1)%g==0) {
                int i,j,v;
                need(bool(input>>i>>j>>v) && i==c && j==d && v>=-6 && v<=6,"table data");
                need(table[Q][d%Q]==100,"duplicate");
                table[Q][d%Q]=v;
                ++count;
            }
            for (int r=1; r<Q; r+=2)
                need(table[Q][r]!=100 && table[Q][r]==table[Q][Q-r],"reflection");
        }
        input >> std::ws;
        need(count==13824 && input.eof(),"length");
        for (int c=1; c<N; c+=2) {
            int Q=N/std::gcd(c,N);
            int a=c,b=Q,u=1,v=0;
            while (b) {
                int k=a/b;
                a-=k*b; std::swap(a,b);
                u-=k*v; std::swap(u,v);
            }
            int inv=(u%Q+Q)%Q;
            need((c*inv)%Q==1,"inverse");
            row[c]={Q,inv,table[Q].data()};
        }
    }
    long long winding(int D) const {
        need(D>1 && D%4==1 && D<=100000000 && std::gcd(D,N)==1,"parameter");
        std::vector<int8_t> chi(D/2+1,1);
        int temp=D, phi=1;
        for (int p=3; p<=temp; p+=2) {
            if (temp%p) continue;
            temp/=p;
            need(temp%p!=0,"squarefree");
            phi*=p-1;
            std::vector<int8_t> legendre(p,-1);
            legendre[0]=0;
            for (int i=1; i<=p/2; ++i) legendre[int64_t(i)*i%p]=1;
            for (int i=1; i<=D/2; ++i) chi[i]*=legendre[i%p];
        }
        long long total=0, edges=0, units=0, mass=0;
        for (int a=1; a<=D/2; ++a) if (chi[a]) {
            int v=D,w=a,prev=0,last=1;
            long long sum=0;
            while (w) {
                int q=prev ? 2*((std::abs(v)+std::abs(w))/(2*std::abs(w)))
                           : 2*(v/(2*w))+1;
                if ((v<0)!=(w<0)) q=-q;
                int next=q*last+prev;
                need(std::abs(next)>std::abs(last) && std::abs(next)<=D && next%2,"denominator");
                Row r=row[std::abs(next)%N];
                int index=(int64_t(r.inv)*std::abs(last))%r.width;
                sum+=r.data[index];
                ++edges;
                prev=last; last=next;
                int rem=v-q*w;
                need(std::abs(rem)<std::abs(w),"remainder");
                v=w; w=rem;
            }
            need(std::abs(last)==D,"last denominator");
            total+=sum*chi[a];
            units+=2; mass+=chi[a];
        }
        need(units==phi && !mass,"units");
        // Opposite fractions double the sum; full period is twice primitive.
        std::cout << D << " units " << units << " edges " << edges
                  << " normalized " << total << '\n';
        return total;
    }
};
}
int main(int argc, char** argv) try {
    std::cout.setf(std::ios::unitbuf);
    Table t("cassels-period-table.txt");
    for (auto [p,k] : {std::pair(29,0), {41,0}, {53,0}, {101,16}})
        need(t.winding(p)==k,"small comparison");
    for (int j=1; j<argc; ++j) {
        const std::string argument(argv[j]);
        std::size_t parsed=0;
        const int D=std::stoi(argument,&parsed);
        need(parsed==argument.size(),"invalid twist parameter");
        const long long value=t.winding(D);
        if (D==4822161) need(value==1024,"first winding");
        if (D==86367369) need(value==16384,"second winding");
        if (D==15121) need(value==576,"third winding");
    }
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
