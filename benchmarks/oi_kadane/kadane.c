int kadane(const int *a, int n) {
    int cur = a[0];
    int best = a[0];
    int i = 1;
    while (i < n) {
        int cand = cur + a[i];
        cur = (cand > a[i]) ? cand : a[i];
        best = (cur > best) ? cur : best;
        i = i + 1;
    }
    return best;
}
