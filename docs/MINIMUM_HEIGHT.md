# A positive height gap on all four rational point groups

Author MaxwellLaw, 30 December 2026. The author, MaxwellLaw, used AI as an assistive tool.

For each of the four length-six models, every rational point other than
the identity satisfies **H(P) > 1/10**. Here H is the project's x-normalized
canonical height. On each group, if n is a positive natural number and
nP is the identity, then P is the identity.

The four `branch*_minimum` and four `branch*_no_torsion` declarations in
[MinimumHeight.lean](../LcmSix/MinimumHeight.lean) have no generation,
numerical or local premises. They apply even to points outside the three
displayed generators' span. This formalizes the minimum-height part of
[the saturation argument](../cas/saturation/SMALL_HEIGHT.md) and supplies
the no-torsion input to [the saturation bridge](../LcmSix/SaturationBridge.lean).

## Proof

Let g be the [strong gcd bound](LOCAL_GCD.md), D=32g, and write x=p/q
in lowest terms with q>0. For P different from the identity the denominator
theorem gives q=Z² with Z positive. Put X=p and A=max(|p|,q).

The zero-iterate height estimate gives log A − (log D)/3 ≤ H(P).
If H(P) ≤ 1/10, the strict inequality log(10/9)>1/10 and the integer
inequality 729B³ ≥ 1000D imply A<B. The logarithm inequality follows
by applying log t < t−1 at t=9/10. In particular every possible input
belongs to the closed box −B≤X≤B, 1≤Z≤K, since B<(K+1)².
[MinimumHeightBounds.lean](../LcmSix/MinimumHeightBounds.lean) proves
this implication, including the passage from a nonidentity group point
to its actual primitive coordinates.

| Branch | g | D | B | K | Pairs | Smallest N in the independent check |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (1,2) | 144 | 4608 | 19 | 4 | 156 | 2572 |
| (1,5) | 14400 | 460800 | 86 | 9 | 1557 | 87097 |
| (1,10) | 291600 | 9331200 | 234 | 15 | 7035 | 127822 |
| (2,5) | 32400 | 1036800 | 113 | 10 | 2270 | 67558 |

For each input (X,Z²), apply the homogeneous duplication quartics twice,
dividing by their positive gcd at each step. Let N be the maximum absolute
coordinate of the resulting pair. [MinimumBox.lean](../LcmSix/MinimumBox.lean)
checks N³>1024D on **all 11,018 pairs** by ordinary kernel `decide`.
The check includes nonprimitive pairs and inputs that do not lift to a
rational y. Thus the proof needs no assumption about the completeness of
the older 51-point list. The theorem used in Lean is the strict inequality.
The last column gives separately computed minima.

For an actual input the two steps are definitionally the integer-coordinate
dynamics. The established projective representation theorem identifies their
height with h(4P), including any possible passage through infinity.
The two-iterate lower tail gives

    H(P) ≥ (log N − (log D)/3)/16 > 10 log(2)/48 ≥ 5/48 > 1/10.

The second inequality uses N³>2¹⁰D and the third uses log 2 ≥ 1/2.
This contradicts the assumed small height. The bound 5/48 in this argument
is obtained inside the box only. Globally the conclusion is H(P)>1/10.
Quadraticity gives H(nP)=n²H(P), so nP=0 for n>0 forces P=0.

## Verification and scope

From the pinned checkout run

```sh
lake --wfail build
python3 scripts/check_axioms.py
lake env leanchecker -v LcmSix
python3 scripts/verify_minimum_box.py
```

The [independent check](../scripts/verify_minimum_box.py) compares raw
integer quartics against reduced rational arithmetic using
f′(x)²/(4f(x))−a−2x at each step. It also treats infinity explicitly.
The Python output is not used by Lean. Verification records are listed
in [VERIFICATION.md](VERIFICATION.md).

This completes the positive height gap and torsion-freeness. The remaining
group-generation argument includes the index comparison,
finite reduction certificates and rank interpretation. The analytic and
residual steps still need their Lean connections. The complete length-six
Lean endpoint and the all-length question remain open in this project.

## Determinants of the displayed triples

[RegulatorBounds](../LcmSix/RegulatorBounds.lean) bounds each of the four
actual pairing determinants by 8/5, strictly. The normalization is the
canonical height of the x-coordinate. For entries x, y, z with signed
midpoints a, b, c and absolute error radii r, s, t, the error in xyz
around abc is at most

    (|a| + r)(|b| + s)(|c| + t) − |abc|.

Expanding the product about the midpoints proves this even for repeated
entries. Apply the inequality to the six signed determinant terms,
counting the two equal positive off-diagonal products separately.
The four branch proofs use the actual point and sum intervals, then
check strict rational inequalities. The determinant refers to the
displayed subgroup. Passing to the full group's regulator requires the
separate comparison of lattices and the rank argument.
