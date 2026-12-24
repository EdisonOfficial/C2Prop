void heap_sift_down(int *h, int n, int i) {
  while (2 * i + 1 < n) {
    int l = 2 * i + 1;
    int r = l + 1;
    int best = l;
    if (r < n && h[r] < h[l]) {
      best = r;
    }
    if (h[i] <= h[best]) {
      break;
    }
    int tmp = h[i];
    h[i] = h[best];
    h[best] = tmp;
    i = best;
  }
}
