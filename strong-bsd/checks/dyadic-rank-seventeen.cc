// Primitive derivative mean for ring conductor 64.
// Compile as C++20 with FLINT 3 (Arb), GMP and MPFR.
#define DYADIC_OCTIC_LIBRARY
#include "dyadic-octic.cc"

int main() try {
    primitive_mean(6,1<<20,26,27);
    flint_cleanup();
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
