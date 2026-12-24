unsigned int fast_pow_mod(unsigned int base, unsigned int exp, unsigned int mod) {
    unsigned int res = 1u % mod;
    unsigned int b = base % mod;
    while (exp > 0u) {
        if ((exp & 1u) != 0u) {
            res = (res * b) % mod;
        }
        b = (b * b) % mod;
        exp = exp >> 1u;
    }
    return res;
}
