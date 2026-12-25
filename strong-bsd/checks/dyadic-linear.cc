// Compile with g++ -std=c++17 -O3 dyadic-linear.cc -o dyadic-linear
// A cyclic-vector certificate for the common kernel in dyadic-graph.py.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using Vec = std::vector<int>;
using Row = std::array<int, 7>;

int dot(const int* a, const int* b, int n, int p) {
    int64_t s = 0;
    for (int j = 0; j < n; j++) s += a[j]*b[j];
    return s % p;
}

bool full_degree(const Vec& c, const Vec& rev, int p) {
    int n = c.size()-1;
    // Polynomial part of c(X) sum_j s_j X^(-1-j), in ascending order.
    Vec a(c.rbegin(), c.rend()), b(n);
    for (int i = 0; i < n; i++)
        b[n-i-1] = dot(c.data(), rev.data()+2*n-i-1, i+1, p);
    while (!b.empty() && !b.back()) b.pop_back();
    while (!b.empty()) {
        int inv = 1;
        while (inv < p && inv*b.back()%p != 1) inv++;
        assert(inv != p);
        while (a.size() >= b.size()) {
            int scale = p - a.back()*inv%p;
            int start = a.size()-b.size();
            for (unsigned j = 0; j < b.size(); j++)
                a[start+j] = (a[start+j]+scale*b[j])%p;
            while (!a.empty() && !a.back()) a.pop_back();
        }
        a.swap(b);
    }
    return a.size() == 1;
}

// Return the monic recurrence, starting with the leading coefficient.
Vec recurrence(const Vec& s, int p) {
    const int n = s.size();
    Vec c(n+1), old(n+1), rev(s.rbegin(), s.rend()), inv(p);
    inv[1] = 1;
    for (int j = 2; j < p; j++) inv[j] = p-(p/j)*inv[p%j]%p;
    int len = 0, prev = 0, shift = 1, lead = 1;
    c[0] = old[0] = 1;
    for (int j = 0; j < n; j++, shift++) {
        int delta = dot(c.data(), rev.data()+n-j-1, len+1, p);
        if (!delta) continue;
        int m = p - delta*inv[lead]%p;
        Vec save;
        if (2*len <= j) save.assign(c.begin(), c.begin()+len+1);
        for (int t = 0; t <= prev; t++)
            c[shift+t] = (c[shift+t]+m*old[t])%p;
        if (2*len <= j) {
            old.swap(save);
            prev = len;
            len = j+1-len;
            shift = 0;
            lead = delta;
        }
    }
    c.resize(len+1);
    return c;
}

int main() {
    int p, n, tries;
    std::cin >> p >> n >> tries;
    assert(p > 2 && p < 10000 && n > 0 && n < 100000);
    std::vector<Row> rows(n);
    for (auto& row : rows) for (int& v : row) {
        std::cin >> v;
        assert(std::cin && -n <= v && v <= n);
        v += n;
    }
    std::mt19937 gen(389);
    Vec a(n), b(n), u(n), v(n), w(n), buf(2*n+1), s(2*n);
    auto apply = [&]() {
        for (int i = 0; i < n; i++) {
            buf[n+1+i] = w[i];
            buf[n-1-i] = p-w[i];
        }
        for (int i = 0; i < n; i++) {
            auto& t = rows[i];
            const int h2 = 2*w[i]+buf[t[0]]+buf[t[1]]+buf[t[2]];
            const int h3 = 2*w[i]+buf[t[3]]+buf[t[4]]+buf[t[5]]+buf[t[6]];
            w[i] = (a[i]*h2+b[i]*h3)%p;
        }
    };
    for (int it = 0; it < tries; it++) {
        for (int i = 0; i < n; i++) {
            a[i] = 1+gen()%(p-1);
            b[i] = 1+gen()%(p-1);
            u[i] = gen()%p;
            v[i] = gen()%p;
        }
        w = v;
        for (int i = 0; i < 2*n; i++) {
            s[i] = dot(u.data(), w.data(), n, p);
            apply();
        }
        Vec c = recurrence(s, p);
        std::cerr << "n " << n << " degree " << c.size()-1 << '\n';
        if (int(c.size()) != n+1 || c[n] != 0) continue;
        // Check the recurrence on every available term.
        Vec rev(s.rbegin(), s.rend());
        for (int i = 0; i < n; i++) assert(dot(c.data(), rev.data()+i, n+1, p) == 0);
        assert(full_degree(c, rev, p));
        w = v;
        for (int j = 1; j < n; j++) {
            apply();
            for (int i = 0; i < n; i++) w[i] = (w[i]+c[j]*v[i])%p;
        }
        for (int x : w) std::cout << x << ' ';
        std::cout << '\n';
        return 0;
    }
    return 1;
}
