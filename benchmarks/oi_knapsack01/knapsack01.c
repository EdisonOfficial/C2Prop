void knapsack01(const int *wt, const int *val, int n, int *dp, int cap) {
  for (int c = 0; c <= cap; c++) {
    dp[c] = 0;
  }
  for (int i = 0; i < n; i++) {
    int w = wt[i];
    int v = val[i];
    for (int c = cap; c >= w; c--) {
      if (dp[c - w] + v > dp[c]) {
        dp[c] = dp[c - w] + v;
      }
    }
  }
}
