unsigned int count_down_do(unsigned int n) {
    unsigned int cnt = 0;
    do {
        n = n / 2u;
        cnt = cnt + 1u;
    } while (n > 0u);
    return cnt;
}
