unsigned int mul_loop(unsigned int a, unsigned int b) {
    unsigned int acc = 0;
    unsigned int i = 0;
    while (i < b) {
        acc = acc + a;
        i = i + 1;
    }
    return acc;
}
