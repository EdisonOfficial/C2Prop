int dsu_find(int *parent, int n, int x) {
  while (parent[x] != x) {
    int p = parent[x];
    int gp = parent[p];
    parent[x] = gp;
    x = gp;
  }
  return x;
}
