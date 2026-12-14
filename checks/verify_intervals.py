"""Independent finite checks for Equality intervals in greedy sum avoidance.

Run with Python 3.9+ and no external dependencies.
    python3 verify_intervals.py                 # reproduce the note
    python3 verify_intervals.py 4 10000         # m, number of retained terms
All indices start at 1. The proof in the note does not depend on this program.
"""
from collections import deque
from sys import argv


def greedy(m, count):
    """Yield (n, a_n, latest sum) by testing the integers in order."""
    last = deque(maxlen=m)
    excluded = set()
    x = 0
    for n in range(1, count + 1):
        x += 1
        while x in excluded:
            excluded.remove(x)
            x += 1
        last.append(x)
        total = None
        if n >= m:
            total = sum(last)
            excluded.add(total)
        yield n, x, total


def level_switches(m, last_index):
    """Bit s-1 switches exactly at boundaries of the predicted c_n < s runs."""
    T = m * (m - 1) // 2
    flips = {}
    for s in range(1, T):
        mask = 1 << (s - 1)
        lo, scale = 1, 1
        while lo <= last_index:
            lo += (T - s) * scale                  # zeros
            hi = lo + s * m * scale                # one past the last one
            if lo <= last_index:
                flips[lo] = flips.get(lo, 0) ^ mask
                flips[hi] = flips.get(hi, 0) ^ mask
            lo = hi
            scale *= m * m
    return flips


def long_runs(m, count):
    """Predicted maximal runs of at least m hits, clipped to the sample."""
    T = m * (m - 1) // 2
    scale, before = 1, 0
    while before + m <= count:
        yield before + 1, min(count, before + scale + m - 1)
        before += (1 + m * (T - 1)) * scale
        scale *= m * m


def check(m, count):
    if m < 3 or count < m:
        raise ValueError("Require count >= m >= 3")
    T = m * (m - 1) // 2
    last_index = count - m + 1
    flips = level_switches(m, last_index)
    predicted = 0
    intervals, runs = [], []
    start, end = T, T + m - 1
    run = None
    for n, x, total in greedy(m, count):
        if total is not None:
            k = n - m + 1
            c = total - (m + 1) * k
            # All bits corresponding to s = c+1 through T-1 must be set.
            predicted ^= flips.get(k, 0)
            if not 0 <= c < T or predicted != (1 << (T - 1)) - (1 << c):
                raise AssertionError(("thresholds", m, k, c, predicted))
            # Check the exact recurrence of Conjecture 2.18 separately.
            if k > end:
                start = m * m * start - T
                end = m * m * end + T + m - 1
            if (c == 0) != (start <= k <= end):
                raise AssertionError(("equality", m, k, c, start, end))
            if k == start:
                intervals.append((start, min(end, last_index)))

        upper = n + (n - 1) // m
        if x > upper:
            raise AssertionError(("upper bound", m, n, x, upper))
        if x == upper:
            if run is None:
                run = n
        elif run is not None:
            if n - run >= m:
                runs.append((run, n - 1))
            run = None
        if m == 4 and n in (357, 358, 616, 617):
            print(f"    n={n}   a_n={x}   U_n={upper}")
    if run is not None and count - run + 1 >= m:
        runs.append((run, count))
    expected = list(long_runs(m, count))
    if runs != expected:
        raise AssertionError(("runs", m, runs, expected))
    print(f"m={m:2}   {count:,} terms   {last_index:,} windows   {T-1} thresholds   passed")
    if m == 4 or len(argv) == 3:
        print("    Sum equalities, clipped to sample", intervals)
        print("    Long runs, clipped to sample     ", runs)


if __name__ == "__main__":
    if len(argv) == 1:
        for width in range(3, 31):
            check(width, 3_000_000 if width == 4 else 100_000)
    elif len(argv) == 3:
        check(int(argv[1]), int(argv[2]))
    else:
        raise SystemExit("Usage: python3 verify_intervals.py [m count]")
