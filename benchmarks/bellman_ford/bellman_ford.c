void bellman_ford(const int *eu, const int *ev, const int *ew, int m,
                  int *dist, int n, int src, int inf) {
  for (int i = 0; i < n; i++) {
    dist[i] = inf;
  }
  dist[src] = 0;
  for (int iter = 0; iter < n - 1; iter++) {
    for (int e = 0; e < m; e++) {
      int u = eu[e];
      int v = ev[e];
      int w = ew[e];
      if (dist[u] < inf && dist[u] + w < dist[v]) {
        dist[v] = dist[u] + w;
      }
    }
  }
}
