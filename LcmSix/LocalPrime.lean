/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.HeightCertificates
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Excluding common duplication factors at the five larger bad primes

The argument uses integer divisibility, the cubic derivative, a linear
elimination identity, and the exact second-order Taylor identity. Concrete
residue calculations are checked by Lean's kernel; no residue enumeration,
p-adic completion, or external arithmetic assertion is used.
-/

namespace LcmSix.LocalPrime

/-- The integral monic cubic, also usable over a residue ring. -/
def f {R : Type*} [CommRing R] (a b c x : R) : R := x^3+a*x^2+b*x+c

/-- The formal derivative of the monic cubic. -/
def derivative {R : Type*} [CommRing R] (a b x : R) : R := 3*x^2+2*a*x+b

/-- The numerator of duplication in the affine chart. -/
def F {R : Type*} [CommRing R] (a b c x : R) : R :=
  x^4-2*b*x^2-8*c*x+b^2-4*a*c

/-- The denominator of duplication in the affine chart. -/
def G {R : Type*} [CommRing R] (a b c x : R) : R := 4*f a b c x

/-- The affine numerator is the existing homogeneous numerator at q=1. -/
theorem F_specialize (a b c x : ℤ) : HeightCertificates.F a b c x 1=F a b c x := by
  unfold HeightCertificates.F HeightCertificates.homogeneousQuartic F
  ring

/-- The affine denominator is the existing homogeneous denominator at q=1. -/
theorem G_specialize (a b c x : ℤ) : HeightCertificates.G a b c x 1=G a b c x := by
  unfold HeightCertificates.G HeightCertificates.homogeneousQuartic G f
  ring

/-- A common zero of F and G at an odd prime is a singular cubic root. -/
theorem derivative_square {R : Type*} [CommRing R] (a b c x : R) :
    derivative a b x ^ 2=F a b c x+4*(a+2*x)*f a b c x := by
  unfold derivative F f
  ring

/-- Linear elimination of a cubic and its derivative. -/
theorem linear_identity {R : Type*} [CommRing R] (a b c x : R) :
    (6*b-2*a^2)*x+(9*c-a*b)=9*f a b c x-(3*x+a)*derivative a b x := by
  unfold derivative f
  ring

/-- Exact second-order cubic expansion, valid over any commutative ring. -/
theorem taylor_identity {R : Type*} [CommRing R] (a b c s p t : R) :
    f a b c (s+p*t)=f a b c s+p*t*derivative a b s+
      p^2*t^2*(a+3*s)+p^3*t^3 := by
  unfold f derivative
  ring

/-- At a singular residue, every congruent lift has the same value modulo p^2. -/
theorem second_order_dvd {a b c p s x : ℤ}
    (hx : p ∣ x-s) (hd : p ∣ derivative a b s) :
    p^2 ∣ f a b c x-f a b c s := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨u,hu⟩ := hd
  have he : x=s+p*t := by
    calc
      x = (x-s)+s := by ring
      _ = s+p*t := by rw [ht]; ring
  refine ⟨t*u+t^2*(a+3*s)+p*t^3,?_⟩
  rw [he,taylor_identity,hu]
  ring

/-- A short certificate rules out a local square and a common duplication factor.
The derivative and linear congruences identify the only possible singular
residue; its nonzero value modulo p^2 prevents a square lift. -/
theorem exclude_square_lift {p a b c s x y : ℤ}
    (hp : Prime p) (hfour : ¬p ∣ 4) (hK : ¬p ∣ 6*b-2*a^2)
    (hs : p ∣ (6*b-2*a^2)*s+(9*c-a*b))
    (hder : p ∣ derivative a b s) (hno : ¬p^2 ∣ f a b c s)
    (hsquare : p^2 ∣ y^2-f a b c x)
    (hF : p ∣ F a b c x) (hG : p ∣ G a b c x) : False := by
  have hf : p ∣ f a b c x := (hp.dvd_mul.mp hG).resolve_left hfour
  have hfp : p ∣ derivative a b x := by
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [derivative_square]
    exact dvd_add hF (dvd_mul_of_dvd_right hf _)
  have hlin : p ∣ (6*b-2*a^2)*x+(9*c-a*b) := by
    rw [linear_identity]
    exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hfp _)
  have hprod : p ∣ (6*b-2*a^2)*(x-s) := by
    rw [show (6*b-2*a^2)*(x-s)=
      ((6*b-2*a^2)*x+(9*c-a*b))-((6*b-2*a^2)*s+(9*c-a*b)) by ring]
    exact dvd_sub hlin hs
  have hx : p ∣ x-s := (hp.dvd_mul.mp hprod).resolve_left hK
  have hdelta := second_order_dvd (c:=c) hx hder
  have hp2 : p ∣ p^2 := dvd_pow_self p (by decide)
  have hysq : p ∣ y^2 := by
    simpa only [sub_add_cancel] using dvd_add (hp2.trans hsquare) hf
  have hy := hp.dvd_of_dvd_pow hysq
  have hysq2 : p^2 ∣ y^2 := by
    obtain ⟨u,hu⟩ := hy
    exact ⟨u^2,by rw [hu]; ring⟩
  have hfx : p^2 ∣ f a b c x := by
    simpa only [sub_sub_cancel] using dvd_sub hysq2 hsquare
  apply hno
  simpa only [sub_sub_cancel] using dvd_sub hfx hdelta

/-- The prime 29 does not divide the duplication gcd on a local square point. -/
theorem branch1_2_29 (x y : ℤ)
    (hsquare : (29 : ℤ)^2 ∣ y^2-f (-1) (-65) 261 x)
    (hF : (29 : ℤ) ∣ F (-1) (-65) 261 x)
    (hG : (29 : ℤ) ∣ G (-1) (-65) 261 x) : False := by
  exact exclude_square_lift (s:=15)
    (by norm_num [Int.prime_iff_natAbs_prime]) (by decide) (by decide)
    (by decide) (by decide) (by decide) hsquare hF hG

/-- The prime 103 does not divide the duplication gcd on a local square point. -/
theorem branch1_2_103 (x y : ℤ)
    (hsquare : (103 : ℤ)^2 ∣ y^2-f (-1) (-65) 261 x)
    (hF : (103 : ℤ) ∣ F (-1) (-65) 261 x)
    (hG : (103 : ℤ) ∣ G (-1) (-65) 261 x) : False := by
  exact exclude_square_lift (s:=30)
    (by norm_num [Int.prime_iff_natAbs_prime]) (by decide) (by decide)
    (by decide) (by decide) (by decide) hsquare hF hG

/-- The prime 2687 does not divide the duplication gcd on a local square point. -/
theorem branch1_5_2687 (x y : ℤ)
    (hsquare : (2687 : ℤ)^2 ∣ y^2-f (-1) (-408) 6912 x)
    (hF : (2687 : ℤ) ∣ F (-1) (-408) 6912 x)
    (hG : (2687 : ℤ) ∣ G (-1) (-408) 6912 x) : False := by
  exact exclude_square_lift (s:=1780)
    (by norm_num [Int.prime_iff_natAbs_prime]) (by decide) (by decide)
    (by decide) (by decide) (by decide) hsquare hF hG

/-- The prime 33403 does not divide the duplication gcd on a local square point. -/
theorem branch1_10_33403 (x y : ℤ)
    (hsquare : (33403 : ℤ)^2 ∣ y^2-f 1 (-1633) 97763 x)
    (hF : (33403 : ℤ) ∣ F 1 (-1633) 97763 x)
    (hG : (33403 : ℤ) ∣ G 1 (-1633) 97763 x) : False := by
  exact exclude_square_lift (s:=22245)
    (by norm_num [Int.prime_iff_natAbs_prime]) (by decide) (by decide)
    (by decide) (by decide) (by decide) hsquare hF hG

/-- The prime 15907 does not divide the duplication gcd on a local square point. -/
theorem branch2_5_15907 (x y : ℤ)
    (hsquare : (15907 : ℤ)^2 ∣ y^2-f 1 (-1633) 32963 x)
    (hF : (15907 : ℤ) ∣ F 1 (-1633) 32963 x)
    (hG : (15907 : ℤ) ∣ G 1 (-1633) 32963 x) : False := by
  exact exclude_square_lift (s:=10581)
    (by norm_num [Int.prime_iff_natAbs_prime]) (by decide) (by decide)
    (by decide) (by decide) (by decide) hsquare hF hG

end LcmSix.LocalPrime
