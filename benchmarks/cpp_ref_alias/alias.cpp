void mix(unsigned& dst, const unsigned& src, bool stop) {
    ++dst;
    dst += src;
    if (stop) return;
    dst = 0u;
}

unsigned forward_mix(unsigned& x, unsigned& y) {
    mix(x, y, true);
    return y;
}

unsigned alias_sum(unsigned x) {
    unsigned& alias = x;
    unsigned result = forward_mix(x, alias);
    return x + result;
}
