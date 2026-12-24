int sieve_count(int *is_comp, int n) {
  for (int i = 0; i <= n; i++) {
    is_comp[i] = 0;
  }
  for (int i = 2; i * i <= n; i++) {
    if (is_comp[i] == 0) {
      for (int j = i * i; j <= n; j = j + i) {
        is_comp[j] = 1;
      }
    }
  }
  int cnt = 0;
  for (int i = 2; i <= n; i++) {
    if (is_comp[i] == 0) {
      cnt = cnt + 1;
    }
  }
  return cnt;
}
