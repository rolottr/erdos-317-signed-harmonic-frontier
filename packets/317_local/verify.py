"""Exact local packing and reduced ratio checks. No asymptotic inference."""
from bisect import bisect_left
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
import json
import subprocess
import sys

PAIR = 7
PACK = 13
COVER = 512


def need(ok, msg):
    if not ok:
        print("VIOLATION: " + msg, file=sys.stderr)
        raise SystemExit(10)


def primes(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def cover(n, k, ps):
    m = n // k
    h = lcm(*range(1, m + 1))
    rough = {j for j in range(1, n + 1) if h % j}
    coded = set()
    for p in ps:
        d = p
        while d <= m:
            d *= p
        coded.update(range(d, n + 1, d))
    need(rough == coded and len(rough) <= (k - 1) * len(ps), f"cover {n=} {k=}")
    return h, len(rough)


def pack(points, step, cap):
    largest = max(bisect_left(points, x + step) - i for i, x in enumerate(points))
    need(largest <= cap, f"packing {largest=} {cap=}")
    return largest


def ratio(a, b, d):
    g = gcd(a, b)
    u, v = a // g, b // g
    q = a * v * (v*v - u*u)
    need(q % d == 0 and q >= d, f"ratio {a=} {b=} {d=}")
    return q // d


def cubic(a, C, d):
    need(a * (a*a - C) % d == 0, f"cubic {a=} {C=} {d=}")


def hole(xs, L, h, cap, target):
    # Work in units of 1/L. Test just below the admissible radius.
    radius = Fraction(99 * L, 500 * cap * h)
    need(5 * cap * radius * h < L, "hole premise")
    for i in range(cap + 1):
        y = target + 3*i*radius
        pos = bisect_left(xs, y)
        if all(abs(y-x) > radius for x in xs[max(0, pos-1):pos+1]):
            return
    need(False, "hole missing")


def scales():
    # Probe the limiting case of pi(n) <= n/256 using this upper bound itself.
    for n in (256, 511, 512, 1024, 4095, 8192, 65536):
        for c in (1, 2, 10, (2**(n//4)-1)//5):
            Q = 3**(31*(n//256))
            H = 2**(16*(n//32))
            need(Q <= 2**(n//4) and H <= 2**(n//2), "scale exponents")
            need(5*c*Q*H < 2**n and 3*c*Q*2**(n//2) < 2**n, "radius")


def examples():
    L = lcm(*range(1, 22))
    u = (1,-1,-1,0,-1,-1,1,-1,0,-1,1,1,-1,1,1,0,-1,1,0,1,0)
    B = sum(s * (L//i) for i, s in enumerate(u, 1))
    need(len(u) == 21 and all(abs(s) <= 1 for s in u) and B == 874, "witness 21")
    C = sum((L//i)**2 for i in range(1, 22))
    D = L//lcm(*range(1, 11))
    cubic(B, C, D)
    need(all(a*(a*a-C) % D for a in range(1, B)), "minimality 21")
    print(f"n=21 ratio={B*2**21}/{L} ({B*2**21/L:.9g})")
    L = lcm(*range(1, 27))
    C = sum((L//i)**2 for i in range(1, 27))
    D = L//lcm(*range(1, 14))
    cubic(385, C, D)
    need(all(a*(a*a-C) % D for a in range(1, 385)), "minimal root 26")
    allowed = {0}
    for i in range(1, 27):
        allowed = {(a + s*(L//i)) % 13 for a in allowed for s in (-1, 0, 1)}
    need(385 % 13 not in allowed, "spurious root 26")
    print(f"n=26 root=385 residue={385%13} allowed={sorted(allowed)}")


def controls():
    for name in ("ratio", "pack", "cubic"):
        result = subprocess.run([sys.executable, __file__, "--plant", name],
                                capture_output=True, text=True, check=False)
        need(result.returncode == 10 and result.stderr.startswith("VIOLATION: " + name),
             f"missing calibrated {name} rejection")
        print(result.stderr.strip(), "exit=10")
    ratio(1, 2, 6)
    pack([0, 1, 2], 2, 2)
    cubic(1, 49, 6)
    print("CONTROL_OK")


def main():
    if sys.argv[1:] == ["--self-test"]:
        controls()
        return
    if sys.argv[1:] == ["--plant", "ratio"]:
        ratio(1, 2, 7)
        return
    if sys.argv[1:] == ["--plant", "pack"]:
        pack([0, 1, 2], 2, 1)
        return
    if sys.argv[1:] == ["--plant", "cubic"]:
        cubic(1, 50, 6)
        return
    pairs = 0
    windows = 0
    scales()
    examples()
    for n in range(1, COVER + 1):
        ps = primes(n)
        L = lcm(*range(1, n + 1))
        H = lcm(*range(1, n // 2 + 1))
        need(L <= 2**(16*n), f"mesh {n=}")
        d = L // H
        C = sum((L//i)**2 for i in range(1, n+1))
        if n <= 20:
            attainable = {0}
            for i in range(1, n+1):
                if H % i:
                    attainable = {(a + s*(L//i)) % d for a in attainable for s in (-1, 0, 1)}
            roots = {a for a in range(d) if a * (a*a - C) % d == 0}
            need(roots == attainable, f"modular image {n=}")
            lower = min(roots - {0}, default=d)
        if n <= PACK:
            points = {0}
            for j in range(1, n + 1):
                points = {a + s * (L // j) for a in points for s in (-1, 0, 1)}
            xs = sorted(points)
            for x in xs:
                cubic(x, C, d)
            m = min(x for x in xs if x > 0)
            need(lower <= m, f"cubic lower bound {n=}")
            need((m == 1) == (n <= 4), f"small minimum {n=}")
            p = ps[-1] if ps else 1
            rest = {0}
            for j in range(1, n + 1):
                if j != p:
                    rest = {a + s * (L // j) for a in rest for s in (-1, 0, 1)}
            near = min(abs(a - L // p) for a in rest)
            need(near >= m, f"forced prime {n=}")
            print(f"{n=} L={L} min={m} scaled={m*2**n}/{L} ({m*2**n/L:.7g}) "
                  f"forced={near} distinct={len(xs)} cubic_min={lower}")
            if n <= PAIR:
                for a, b in combinations((x for x in xs if x > 0), 2):
                    ratio(a, b, d)
                    pairs += 1
        for k in (range(1, n+2) if n <= PACK else (1, 2, 3, 5, 8, 16, 32, n+1)):
            h, r = cover(n, k, ps)
            if n <= PACK:
                pack(xs, L // h, 3**r)
                for target in (0, L//p, Fraction(L, 2*n+1)):
                    hole(xs, L, h, 3**r, target)
                windows += len(xs)
        if n in (16, 64, 256, COVER):
            for i, j in combinations(range(1, n + 1), 2):
                need((L // i) * (L // j) % d == 0, f"off diagonal {n=} {i=} {j=}")
    manifest = {"script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                "constants": {"pair": PAIR, "pack": PACK, "cover": COVER,
                              "pairs": pairs, "windows": windows}}
    print(json.dumps(manifest, sort_keys=True))
    if sys.argv[1:] == ["--emit"]:
        Path(__file__).with_name("constants.json").write_text(
            json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    else:
        need(json.loads(Path(__file__).with_name("constants.json").read_text()) == manifest,
             "manifest mismatch")


if __name__ == "__main__":
    main()
