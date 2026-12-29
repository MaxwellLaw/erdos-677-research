# Kernel-checked strong local gcd bounds

Author: MaxwellLaw. Checkpoint: 27 October 2026, evening.
The author, MaxwellLaw, used AI as an assistive tool.

This layer formalizes the rational-point local gcd bounds used by the
existing written minimum-height proof. For every actual rational point P
on each curve, including infinity, let (p,q) be its canonical primitive
integer x-coordinate pair and let d=gcd(F(p,q),G(p,q)). The new endpoints
in `LcmSix/StrongGcd.lean` prove the following divisibilities.

| Branch | Integral cubic coefficients (a,b,c) | d divides | 32 times this bound |
| --- | --- | --- | --- |
| (1,2) | -1,-65,261 | 144 | 4608 |
| (1,5) | -1,-408,6912 | 14400 | 460800 |
| (1,10) | 1,-1633,97763 | 291600 | 9331200 |
| (2,5) | 1,-1633,32963 | 32400 | 1036800 |

Here F and G are the existing homogeneous quartic doubling polynomials.
The theorem arguments are actual Mathlib rational elliptic points, with
no local-square, primitivity, unit-denominator, support or enumeration
premise left to discharge. These are stronger than the older universal
primitive-pair resultant bounds R. They are specific to actual curve points.

## Proof correspondence

1. `PointArithmetic.lean` proves that clearing the rational cubic equation
   yields the integer square q*(p^3+a*p^2*q+b*p*q^2+c*q^3). It also proves
   that the reduced x-denominator is a square, though the local proof only
   needs the first square witness.
2. `LocalNormalization.lean` proves F(p,q) coprime to q. Thus any modulus
   dividing F is coprime to q. Normalization uses a proved unit in ZMod M,
   including composite prime-power moduli; mere nonzeroness is never used
   to cancel q. Multiplication by q inverse and its square gives an actual
   affine square solution in the residue ring.
3. `LocalSmall.lean` checks all eleven needed small prime-power exclusions.
   Six shared bitmasks cover every square residue. For each branch/modulus,
   every covered cubic residue excludes simultaneous vanishing of F and G.
   Ordinary `decide` checks all finite obligations inside Lean. The two
   linear-size tables avoid a quadratic pair enumeration.
4. `LocalPrime.lean` proves a general large-prime argument by polynomial
   identities and integer divisibility. A common zero forces both the cubic
   and its derivative to vanish. Linear elimination identifies the singular
   root; a second-order Taylor identity contradicts the square condition
   modulo the prime squared. The five concrete primes are 29, 103, 2687,
   33403 and 15907. Their primality, invertible linear coefficients and
   nonzero lifts are proved by ordinary kernel-checked arithmetic.
5. `LocalPrimeBridge.lean` normalizes in the prime-square residue ring and
   lifts to integers before invoking that argument. `LocalSupport.lean`
   combines the existing resultant support with the eleven small-prime-power
   and five large-prime exclusions, using a universal prime-power divisibility
   criterion. No enormous resultant divisor list is enumerated.
6. `StrongGcd.lean` supplies all premises from actual elliptic points.
   Infinity has primitive pair (1,0) and is explicitly covered. The four
   `branch*_divisor_dvd` declarations are unconditional endpoint theorems.
7. `StrongHeight.lean` reuses the already proved global quartic real bounds
   and actual doubling map. It proves, on every actual point,
   `h(2P)-4*h(P) >= -log(32*gmax)`, and for every N the corresponding
   canonical-height lower enclosure
   `H(P) >= 4^(-N)*(h(2^N P)-log(32*gmax)/3)`.
   In particular, `H(P) >= h(P)-log(32*gmax)/3`. The existing upper tail
   `4^(-N)*log(C)/3` is unchanged.

The small moduli are respectively (32,27), (128,27,125), (32,2187,125),
and (32,243,125). Their exponents are exactly one above the allowed gcd
valuations. The finite tests prove universal residue statements; they are
not empirical bounded searches for rational points.

## Scope and reproduction

This is new formalization of the already published written/exact local
argument in [SMALL_HEIGHT.md](../cas/saturation/SMALL_HEIGHT.md), not a new
claim to mathematical priority. The stronger height tail serves the next
minimum-height layer. The subsequent [minimum-height proof](MINIMUM_HEIGHT.md) now completes
the box exhaustion and proves `H(P)>1/10` for nonzero P.
Full-group generation, descent, saturation interpretation, elliptic
integration, the effective analytic bound and the complete residual-to-LCM
chain still lack a complete Lean connection. The written/exact k=6 theorem
remains proved; its complete Lean endpoint and the unrestricted original
problem remain unfinished. Fixed k=6 does not qualify as a whole-problem
award solution.

With the pinned toolchain and dependencies:

```sh
lake --wfail build
python3 scripts/check_axioms.py
python3 scripts/export_local_small.py
lake env leanchecker -v LcmSix
```

The exporter supplies data, not axioms. No CAS output, native_decide,
sorry, custom mathematical axiom or unproved numerical premise is used by
the endpoints. See [VERIFICATION.md](VERIFICATION.md) for the actual execution
record, complete source SHA and dependency-cache disclosure.
