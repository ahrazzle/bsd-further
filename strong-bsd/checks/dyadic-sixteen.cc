// Primitive derivative mean for ring conductor 32.
#define DYADIC_OCTIC_LIBRARY
#include "dyadic-octic.cc"
int main() try {
    primitive_mean(5,1<<19,21,22);
    flint_cleanup();
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
