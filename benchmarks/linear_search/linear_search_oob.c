int linear_search(int a[], int n, int target) {
    int i = 0;
    while (i <= n) {
        if (a[i] == target) {
            return i;
        }
        i = i + 1;
    }
    return -1;
}
