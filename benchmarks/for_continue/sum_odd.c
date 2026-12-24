unsigned int sum_odd(unsigned int n) {
    unsigned int acc = 0;
    for (unsigned int i = 0; i < n; i++) {
        if ((i & 1u) == 0u) {
            continue;
        }
        acc = acc + i;
    }
    return acc;
}
