void add_old(unsigned& dst, const unsigned& old) {
    ++dst;
    dst += old;
}

unsigned with_temp(unsigned x) {
    add_old(x, +x);
    return x;
}
