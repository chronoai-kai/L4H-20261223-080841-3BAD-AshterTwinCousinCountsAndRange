from math import isqrt
from pathlib import Path
from time import monotonic
import argparse

parser = argparse.ArgumentParser()
parser.add_argument("module", choices=("ExtendedWindow", "TopWindow"))
parser.add_argument("start", type=int)
parser.add_argument("count", type=int)
parser.add_argument("overlap", type=int)
args = parser.parse_args()
label = "extended" if args.module == "ExtendedWindow" else "top"
base = args.start - args.overlap
width = args.count + args.overlap
bound = isqrt(6 * (base + width))
assert base > 0 and 0 < args.overlap and 0 < args.count

started = monotonic()
status = "failed"
try:
    small_limit = max(bound + 1, 6 * args.overlap + 2)
    prime_small = bytearray([1]) * small_limit
    prime_small[:2] = b"\0\0"
    for p in range(2, isqrt(small_limit - 1) + 1):
        if prime_small[p]:
            prime_small[p*p::p] = bytes(len(prime_small[p*p::p]))
    cousin_candidates = bytearray([1]) * width
    for p in range(5, bound + 1):
        if not prime_small[p]:
            continue
        for residue in (p // 6, (5 * p) // 6):
            j = (residue - base) % p
            cousin_candidates[j::p] = bytes(len(cousin_candidates[j::p]))
    packed = bytearray((width + 7) // 8)
    for j, active in enumerate(cousin_candidates):
        if active:
            packed[j // 8] |= 1 << (j % 8)
    candidates = int.from_bytes(packed, "little")
    remaining = ((1 << args.count) - 1) << args.overlap
    choices = []
    for i in range(1, args.overlap + 1):
        if prime_small[6*i-1] and prime_small[6*i+1]:
            hit = remaining & (candidates << i)
            if hit:
                choices.append(i)
                remaining ^= hit
                if not remaining:
                    break
    if remaining:
        first = (remaining & -remaining).bit_length() - 1
        raise ArithmeticError(f"missing {remaining.bit_count()} base sums, first at {base + first}")
    lo = 3 * args.start
    stop = 3 * (args.start + args.count)
    module = f"""import SegmentCoverage

namespace AshterSegment

def {label}Choices : List Nat := {choices}

theorem {label}Certificate : covers {base} {width} {bound} {args.overlap} {args.count}
    {label}Choices = true := by decide +kernel

theorem verified{label.capitalize()}Window (n : Nat) (lower : {lo} ≤ n) (upper : n < {stop}) :
    ∃ p q, ashterPair n p q :=
  coveragePrimePairs {label}Certificate (by decide) (by decide) lower upper

end AshterSegment

#print axioms AshterSegment.verified{label.capitalize()}Window
"""
    Path(f"{args.module}.lean").write_text(module)
    status = "complete"
    print(f"base={base} width={width} trial_bound={bound} choices={len(choices)} last_shift={choices[-1]}")
    print(f"{args.count} base sums, {stop-lo} half-sums, inclusive even endpoints {2*lo} and {2*stop-2}")
finally:
    print(f"status={status} elapsed_seconds={monotonic()-started:.3f}", flush=True)
