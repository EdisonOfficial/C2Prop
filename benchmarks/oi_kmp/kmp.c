void kmp_prefix(const int *s, int *pi, int n) {
  if (n > 0) {
    pi[0] = 0;
    int i = 1;
    while (i < n) {
      int j = pi[i - 1];
      while (j > 0 && s[i] != s[j]) {
        j = pi[j - 1];
      }
      if (s[i] == s[j]) {
        j = j + 1;
      }
      pi[i] = j;
      i = i + 1;
    }
  }
}
