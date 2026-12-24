unsigned int sum_to_n(unsigned int n) {
    unsigned int acc = 0;
    unsigned int i = 0;
    while (i < n) {
        i = i + 1;
        acc = acc + i;
    }
    return acc;
}
