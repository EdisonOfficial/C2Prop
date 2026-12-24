void dijkstra(const int *w, int *dist, int *vis, int n, int src, int inf) {
  for (int i = 0; i < n; i++) {
    dist[i] = inf;
    vis[i] = 0;
  }
  dist[src] = 0;
  for (int iter = 0; iter < n; iter++) {
    int u = -1;
    for (int i = 0; i < n; i++) {
      if (vis[i] == 0 && (u == -1 || dist[i] < dist[u])) {
        u = i;
      }
    }
    if (u == -1 || dist[u] >= inf) {
      break;
    }
    vis[u] = 1;
    for (int v = 0; v < n; v++) {
      int alt = dist[u] + w[u * n + v];
      if (alt < dist[v]) {
        dist[v] = alt;
      }
    }
  }
}
