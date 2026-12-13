# A terminal-window refinement for exponential first-passage percolation on ℤ²

**Result.** For independent mean-one exponential passage times on the undirected nearest-neighbor bonds of the square lattice, the axial time constant satisfies **μ(e₁) ≥ 0.3843340577**. The increase over the rounded lower endpoint 0.3843339737 in [Standrik’s pinned supplement](https://github.com/astandrik/eden-fpp-lean/blob/fd00196a80c774dca98157cc0abf645d2a794d41/axial-proof.md) is 0.0000000840. This is a small numerical refinement of an existing certificate, not a new comparison theorem or a determination of the exact constant.

## What changes

At rate c = 13,728,493 / 10⁷, the [original ten integer tables](https://github.com/astandrik/eden-fpp-lean/blob/fd00196a80c774dca98157cc0abf645d2a794d41/runs/lower-scalar.log) failed two terminal tests. The largest equal- and unequal-maximum residuals were +4,156 and +738. This is a failure of that witness, not a proof that the rate is infeasible.

Keep q = 59/100, all eight tables for widths 6–9, and the original proposal schedule. Regenerate all four signed envelopes at the lower rate c. Starting from the quantized width-10 pair, perform **65 further search iterations** at c, with negative clip 2.4 × 10⁻⁷, floor −0.00018, gain 0.69, momentum 0.40 and final four steps at momentum 0.10. Quantize again at scale 10¹⁰. Floating point only proposes the pair; all acceptance tests use the original outward-rounded integer scan.

| Width | Equal cases | Unequal finite cases | Max. equal | Max. unequal |
|---:|---:|---:|---:|---:|
| 6 | 33,011,369 | 35,135,451 | 115,249,152 | 76,672,135 |
| 7 | 22,075,201 | 21,486,536 | 19,322,818 | 9,511,120 |
| 8 | 7,343,321 | 19,334,865 | 2,065,863 | 1,226,156 |
| 9 | 8,192,761 | 23,673,734 | 283,466 | 24,164 |
| 10 | 3,899,059 | 12,863,851 | **−653** | **−537** |

Positive intermediate residuals are passed to the next width. The final infinite-gap bound uses T = −5,368,921 and h = 221,413. Its cleared numerator T·100¹³ + 2h·59¹⁴ equals −534149507556889969844883415397414; the ceiling after division by 41·100¹³ is **−130,280**. The five lower coefficients are 3,174,609,244, −1,000,000,015, −99,999,998, −48,000,002 and −221,413. Their width-weighted sum is 10,813,441,227 > 0.

## Why this suffices

By the [five-window comparison and tail argument](https://github.com/astandrik/eden-fpp-lean/blob/fd00196a80c774dca98157cc0abf645d2a794d41/evidence/eden-fpp-time-constant-z2/astandrik-8/README.md), the positive sum ensures a positive potential V on the cyclic covering chain. The three nonpositive terminal bounds imply 2(L−c)V ≤ 0, where L is its generator. The stopped exponential supermartingale and the covering comparison then give E[exp(−cTₙ)] ≤ qⁿ for passage to the line x = n. Every path to ne₁ must cross that line. For b < −log(q)/c, the probability of reaching ne₁ by time bn is at most (q exp(cb))ⁿ, which is summable. Borel–Cantelli gives μ(e₁) ≥ −log(q)/c. Using 32 positive terms of 2 atanh(41/159) and rounding down yields the stated endpoint.

## Replay

The source is Anton Standrik’s Apache-2.0 [program](https://github.com/astandrik/eden-fpp-lean/blob/fd00196a80c774dca98157cc0abf645d2a794d41/evidence/eden-fpp-time-constant-z2/astandrik-8/run.py), originally [Left to Solve PR #451](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/451), including its upstream credits. Only the final proposal schedule changes; all audit formulae and upper-bound code are unmodified. Save the diff below as `refine.patch` or use the accompanying file. In a clean directory, with Python 3.12 and NumPy installed, run:

```sh
set -eu
curl -fsSL 'https://raw.githubusercontent.com/astandrik/eden-fpp-lean/fd00196a80c774dca98157cc0abf645d2a794d41/evidence/eden-fpp-time-constant-z2/astandrik-8/run.py' -o run.py
echo 'a72e1b4541c78cc3bde53c35f1aa073b62c8837ab5a7ebc995b28b321b9c499d  run.py' | sha256sum -c -
patch -p1 < refine.patch
echo 'a2222ba085f3ba2df27b62279e50dc0ecb886e73c8fa68c29bee422d102dd62f  run.py' | sha256sum -c -
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py
```

The local replay used Python 3.12.16 and NumPy 2.3.5, with the original routines instrumented to record intermediate results. The challenge specifies NumPy 2.2.6. A different floating-point proposal is acceptable only if it passes every integer test. This is a local verification, not an independent implementation, a formal proof of the scanner, or an official review. The log excerpt records all ten hashes, with the last two given here for comparison:

```text
g10  e36d265ef19087891edef57c47e77c3c7dc0e69783dae7dda7d485bd00114199
f10  55ce4a337797c399dc766a89d496ccde71dab8caea99304dbc8b28ace1d6f093
```

```diff
--- a/run.py
+++ b/run.py
@@ -3571,7 +3571,7 @@
     return integers(a),integers(b)
 
 def lower_bound():
-    global RATE
+    global RATE, TEST_RATE
     RATE=SEARCH_RATE
     g,f=fine()
     print("six-row proposal",monotonic()-start_time,resource.getrusage(0).ru_maxrss,flush=True)
@@ -3619,10 +3619,16 @@
     RATE=TEST_RATE
     last=fifth()
     minima=[int(g[g>0].min())]+[min(0,int(v.min())) for v in (h,k,x)]
-    del g,f,h,j,k,t,x,y
     depth(3,10)
     ra,rb,_=find(a/SCALE_LO,b/SCALE_LO,[RATE*10000]*56,
                  9e-7,-.00018,forcing=last)
+    a,b=integers(ra),integers(rb)
+    RATE=TEST_RATE=13728493
+    last=fifth()
+    del g,f,h,j,k,t,x,y
+    depth(3,10)
+    ra,rb,_=find(a/SCALE_LO,b/SCALE_LO,[RATE*10000]*65,
+                 2.4e-7,-.00018,forcing=last)
     a,b=integers(ra),integers(rb)
     minima.append(min(0,int(a.min())))
     dyadic=sum((1<<j)*v for j,v in enumerate(minima))
```

## Exact replay excerpt

```text
Local scan excerpt | Python 3.12.16, NumPy 2.3.5 | instrumented replay
The elapsed time on the R10 line includes earlier exploratory trials.

Final-rate transfers (widths 6 to 9) and the successful width-10 refinement:
equal maxima 33011369 worst 115249152
unequal maxima 35135451 worst 76672135 scaled tail 1003209127
SHA256 g,f 0ed986c3db6110229bda120c446c3983c4615b619ce4eed20a32d919c437c33c d1215da72a4e9cdb0219954f5d3fd8b36554a42b440cdd0c5c0a69ff0b7b5d79
minimum 3174609244 valid 2685817 positive 974345 max 115249152
equal maxima 22075201 worst 19322818
unequal maxima 21486536 worst 9511120 scaled tail -1599957819
SHA256 g,f e5493d0d008f453c20eb8d0fdfd6146996aff195fc8167a65d022770893319ef ada54c04146620a7a04e1c4669e3ccdaee77f880ce92824f90eec685b0ebce1d
minimum -1000000015 valid 1288991 positive 495007 max 19322818
equal maxima 7343321 worst 2065863
unequal maxima 19334865 worst 1226156 scaled tail -841766882
SHA256 g,f d670897dd12029193ad5b025c17cb8e3ffd428bc480f33fbd7f9e44fea75ee1a 26e86628a532870d09bf42c26e6d000977d6bbc3d07a7d426ab3eaf68c61500a
minimum -99999998 valid 1690981 positive 416092 max 2065863
equal maxima 8192761 worst 283466
unequal maxima 23673734 worst 24164 scaled tail -686787590
SHA256 g,f 36204a47a4cafc401a2d50834e1a7d19e1c65df0c6d1db401e004925b5347395 574138095ba8145c28775306b4188b983cd058aa638d3e068c67c7eace991af3
minimum -48000002 valid 989527 positive 1186 max 283466
search 3 50 5.5 s 1.90084392670542e-10 -2.1923631720710546e-05 -2.1923631720710546e-05
search 3 64 7.0 s -7.1549948188476264e-09 -2.213072730228305e-05 -2.213072730228305e-05
equal maxima 3899059 worst -653
unequal maxima 12863851 worst -537 scaled tail -5368921
SHA256 g,f e36d265ef19087891edef57c47e77c3c7dc0e69783dae7dda7d485bd00114199 55ce4a337797c399dc766a89d496ccde71dab8caea99304dbc8b28ace1d6f093
signed tail test -534149507556889969844883415397414 negative allowance 221413
R10 13728493 (-653, -537, -130280) mins [3174609244, -1000000015, -99999998, -48000002, -221413] margins 387066598 10813441227 508.954646743 peak 1211896

Strict terminal audit with the same witness:
equal maxima 3899059 worst -653
unequal maxima 12863851 worst -537 scaled tail -5368921
SHA256 g,f e36d265ef19087891edef57c47e77c3c7dc0e69783dae7dda7d485bd00114199 55ce4a337797c399dc766a89d496ccde71dab8caea99304dbc8b28ace1d6f093
signed tail test -534149507556889969844883415397414 negative allowance 221413
Strict 93 3843340577/10000000000

```
