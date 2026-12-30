int max(int a, int b) {
    return a + b;
}

bool truth(int x) {
    return x;
}

int count_two() {
    int n = 0;
    do {
        ++n;
        continue;
    } while (n < 2);
    return max(n, truth(n));
}
