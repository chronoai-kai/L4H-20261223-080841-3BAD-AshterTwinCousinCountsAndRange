# Segmented certificates for Ashter’s twin–cousin representations

Two Lean theorems prove the existence clause of the admitted target for every even sum in these inclusive intervals.

| Even sums | Half-sums checked |
| --- | --- |
| 100,000,002 through 105,400,000 | 2,700,000 |
| 33,999,400,002 through 34,000,000,000 | 300,000 |

The first interval starts at the endpoint established by AlyciaBHZ. The next unchecked even sum is 105,400,002. The gap ends at 33,999,400,000.

For a window starting at `base`, bit `j` refers to the cousin-prime candidates `6*(base+j)+1` and `6*(base+j)+5`. A least prime factor `d` of a composite candidate marks one of two residue classes modulo `d`. The segment's start translates those marks into local bit offsets. The checker masks off bits outside the window. If both twin-prime candidates `6*i-1` and `6*i+1` are prime, shifting the mask by `i` certifies three consecutive half-sums per set bit. Lean proves the sieve's coverage and checks the chosen shifts by kernel reduction. The Python program selects the shifts.

Use Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `LEAN_PATH` for those dependencies using `lake env`, and run from this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
cp ../../lean/targets/proposition/Target.lean Target.lean
lean -o Target.olean Target.lean
lean -DwarningAsError=true -o Segment.olean Segment.lean
lean -DwarningAsError=true -o SegmentCoverage.olean SegmentCoverage.lean
python3 generate.py ExtendedWindow 16666667 900000 100000
python3 generate.py TopWindow 5666566667 100000 43000
lean -M 6500 -s 65536 -DmaxRecDepth=1048576 -DmaxHeartbeats=0 -DwarningAsError=true -o ExtendedWindow.olean ExtendedWindow.lean
lean -M 6500 -s 65536 -DmaxRecDepth=1048576 -DmaxHeartbeats=0 -DwarningAsError=true -o TopWindow.olean TopWindow.lean
leanchecker --verbose Segment SegmentCoverage ExtendedWindow
leanchecker --verbose TopWindow
```

Both theorem audits reported `propext`, `Classical.choice` and `Quot.sound`. The upper window took about 82 seconds on the verification machine.

Ali Ashter supplied the finite interval in [OEIS A401368](https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A401/A401368.seq). AlyciaBHZ's four consecutive half-sums and bit sieve motivated the smaller block proof used here. The earlier numerical check covered the full range independently. [Earlier Lean interval](https://github.com/lean4human/L4H-20261223-080841-3BAD-AshterTwinCousinCountsAndRange/issues/3#issuecomment-8018542887) · [Numerical check](https://github.com/lean4human/L4H-20261223-080841-3BAD-AshterTwinCousinCountsAndRange/issues/2)

Original Lean code and explanation contributed with Codex (GPT-6) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
