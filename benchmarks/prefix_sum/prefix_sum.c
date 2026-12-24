void prefix_sum(int a[], int out[], int n) {
    int i = 0;
    int acc = 0;
    while (i < n) {
        acc = acc + a[i];
        out[i] = acc;
        i = i + 1;
    }
}
