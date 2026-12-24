#!/usr/bin/env bash
# Run a full Lean build on a hosted runner without losing the runner.
#
#   ./tools/lean_headroom.sh ./tools/check_lean.sh [ARGS...]
#
# Near the end of the build the heaviest `decide +kernel` modules overlap and
# exhaust the 16 GB runner, which then reports only "shutdown signal". This adds
# swap, shields the runner from the OOM killer and confines the build to a
# cgroup, with the limits of the digest-pinned lean-proofs job in ci.yml
# (tests/test_lean_headroom.py keeps the two equal). The command, its stdout and
# its exit status are unchanged; everything printed here goes to stderr.
set -euo pipefail
if [ "${GITHUB_ACTIONS:-}" != true ] || [ "$#" -eq 0 ]; then
    echo "usage, on a disposable GitHub Actions runner only: lean_headroom.sh COMMAND [ARGS...]" >&2
    exit 2
fi

add_swap() {
    local dir=/ reserve=2 size
    avail_gb() { df -BG --output=avail "$1" | tail -1 | tr -dc 0-9; }
    target() { df --output=target "$1" | tail -1; }
    if [ -d /mnt ] && [ "$(avail_gb /mnt)" -gt "$(avail_gb /)" ]; then dir=/mnt; fi
    # Leave room for the two Mathlib copies when swap shares the workspace disk.
    if [ "$(target "$dir")" = "$(target "$PWD")" ]; then reserve=30; fi
    size=$(( $(avail_gb "$dir") - reserve )); size=$(( size > 16 ? 16 : size ))
    if [ "$size" -lt 4 ]; then
        echo "::warning::Only $(avail_gb "$dir") GB free on $dir; no extra swap added."
        return
    fi
    sudo fallocate -l "${size}G" "$dir/psc-lean-swap"
    sudo chmod 600 "$dir/psc-lean-swap"
    sudo mkswap "$dir/psc-lean-swap"
    sudo swapon "$dir/psc-lean-swap"
}

shield_runner() {
    local pid
    for pid in $(pgrep -f 'Runner\.(Listener|Worker)'); do
        echo -1000 | sudo tee "/proc/$pid/oom_score_adj"
    done
}

# Above 12 GB the build's pages go to swap, and it gets a fifth of the CPU
# weight, so the runner keeps its memory and its CPU.
confine_build() {
    echo '+memory +cpu' | sudo tee /sys/fs/cgroup/cgroup.subtree_control
    sudo mkdir -p "$cg"
    echo 12G | sudo tee "$cg/memory.high"
    echo 20 | sudo tee "$cg/cpu.weight"
    echo "$$" | sudo tee "$cg/cgroup.procs"
}

# One line a minute, so a starved runner leaves a trace of the peak.
sample() {
    while sleep 60; do
        echo "[resources] $(date -u +%H:%M:%S) $(free -m | awk '/^Mem:/{u=$3; a=$7} /^Swap:/{s=$3}
            END{printf "mem_used=%dM avail=%dM swap_used=%dM", u, a, s}') build=$(( $(cat "$cg/memory.current") / 1048576 ))M"
    done
}

cg=/sys/fs/cgroup/psc-lean-build
{ add_swap; shield_runner; confine_build; swapon --show || true; free -m; } >&2
sample >&2 &
sampler=$!
status=0
"$@" || status=$?
# End its `sleep` too, or that keeps the step's output open for up to a minute.
pkill -P "$sampler" 2>/dev/null || true
kill "$sampler" 2>/dev/null || true
if [ "$status" -ne 0 ]; then
    { sudo dmesg | grep -iE 'out of memory|oom-kill|killed process' || echo 'No out-of-memory kills recorded.'; } >&2
fi
exit "$status"
