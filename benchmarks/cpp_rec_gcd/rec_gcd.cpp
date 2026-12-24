int rec_gcd(int a, int b) {
    if (b == 0) {
        return a;
    }
    return rec_gcd(b, a % b);
}
