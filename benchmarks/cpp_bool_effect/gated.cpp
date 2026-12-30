bool tick(bool& flag) {
    flag = !flag;
    return flag;
}

bool gated(bool enabled, bool& flag) {
    return enabled && tick(flag);
}
