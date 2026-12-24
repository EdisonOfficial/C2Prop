int sum_i32(int n) {
    if (n % 2 == 0) {
        return (n / 2) * (n - 1);
    } else {
        return n * ((n - 1) / 2);
    }
}
