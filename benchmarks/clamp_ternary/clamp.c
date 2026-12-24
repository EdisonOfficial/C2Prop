int clamp_i32(int x, int lo, int hi) {
    return (x < lo) ? lo : ((x > hi) ? hi : x);
}
