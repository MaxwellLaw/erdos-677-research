/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Prime-support assembly of the four strong local gcd bounds

This is a natural-number divisibility result. The universal resultant support
and the local prime-power exclusions are explicit premises, to be discharged
for actual rational elliptic points by the separate normalization argument.
No divisor list of a large resultant is enumerated.
-/

namespace LcmSix.LocalSupport

/-- A failed next prime power bounds the exponent of every dividing power.
Primality is not required for this elementary step. -/
theorem exponent_le_of_not_dvd {p d v k : ℕ}
    (hnext : ¬p^(v+1) ∣ d) (hdiv : p^k ∣ d) : k ≤ v := by
  by_contra h
  apply hnext
  exact (pow_dvd_pow p (by omega : v+1 ≤ k)).trans hdiv

/-- Four-prime support and four local exponent bounds assemble into divisibility.
The support exponents can be arbitrarily large. -/
theorem dvd_of_four_prime_power_bounds
    {d p1 p2 p3 p4 r1 r2 r3 r4 v1 v2 v3 v4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hsupport : d ∣ p1^r1*p2^r2*p3^r3*p4^r4)
    (h1 : ¬p1^(v1+1) ∣ d) (h2 : ¬p2^(v2+1) ∣ d)
    (h3 : ¬p3^(v3+1) ∣ d) (h4 : ¬p4^(v4+1) ∣ d) :
    d ∣ p1^v1*p2^v2*p3^v3*p4^v4 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hk
  by_cases hk0 : k=0
  · simp [hk0]
  have hs : p ∣ p1^r1*p2^r2*p3^r3*p4^r4 :=
    (dvd_pow_self p hk0).trans (hk.trans hsupport)
  have heq : p=p1 ∨ p=p2 ∨ p=p3 ∨ p=p4 := by
    rcases hp.dvd_mul.mp hs with h123 | h4
    · rcases hp.dvd_mul.mp h123 with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact Or.inl (Nat.prime_eq_prime_of_dvd_pow hp hp1 h1)
        · exact Or.inr (Or.inl (Nat.prime_eq_prime_of_dvd_pow hp hp2 h2))
      · exact Or.inr (Or.inr (Or.inl (Nat.prime_eq_prime_of_dvd_pow hp hp3 h3)))
    · exact Or.inr (Or.inr (Or.inr (Nat.prime_eq_prime_of_dvd_pow hp hp4 h4)))
  rcases heq with rfl | rfl | rfl | rfl
  · exact (pow_dvd_pow p (exponent_le_of_not_dvd h1 hk)).trans
      ⟨p2^v2*p3^v3*p4^v4,by ring⟩
  · exact (pow_dvd_pow p (exponent_le_of_not_dvd h2 hk)).trans
      ⟨p1^v1*p3^v3*p4^v4,by ring⟩
  · exact (pow_dvd_pow p (exponent_le_of_not_dvd h3 hk)).trans
      ⟨p1^v1*p2^v2*p4^v4,by ring⟩
  · exact (pow_dvd_pow p (exponent_le_of_not_dvd h4 hk)).trans
      ⟨p1^v1*p2^v2*p3^v3,by ring⟩

/-- Resultant support and the exact local exclusions for branch (1,2). -/
theorem branch1_2 (d : ℕ) (hR : d ∣ 47362584674304)
    (h32 : ¬32 ∣ d)
    (h27 : ¬27 ∣ d)
    (h29 : ¬29 ∣ d)
    (h103 : ¬103 ∣ d)
    : d ∣ 144 := by
  have h := dvd_of_four_prime_power_bounds
    (d:=d) (p1:=2) (r1:=16) (v1:=4)
    (p2:=3) (r2:=4) (v2:=2)
    (p3:=29) (r3:=2) (v3:=0)
    (p4:=103) (r4:=2) (v4:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; exact hR)
    (by norm_num; exact h32)
    (by norm_num; exact h27)
    (by norm_num; exact h29)
    (by norm_num; exact h103)
  norm_num at h
  exact h

/-- Resultant support and the exact local exclusions for branch (1,5). -/
theorem branch1_5 (d : ℕ) (hR : d ∣ 239541243494400000000)
    (h128 : ¬128 ∣ d)
    (h27 : ¬27 ∣ d)
    (h125 : ¬125 ∣ d)
    (h2687 : ¬2687 ∣ d)
    : d ∣ 14400 := by
  have h := dvd_of_four_prime_power_bounds
    (d:=d) (p1:=2) (r1:=20) (v1:=6)
    (p2:=3) (r2:=4) (v2:=2)
    (p3:=5) (r3:=8) (v3:=2)
    (p4:=2687) (r4:=2) (v4:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; exact hR)
    (by norm_num; exact h128)
    (by norm_num; exact h27)
    (by norm_num; exact h125)
    (by norm_num; exact h2687)
  norm_num at h
  exact h

/-- Resultant support and the exact local exclusions for branch (1,10). -/
theorem branch1_10 (d : ℕ) (hR : d ∣ 15179797184495846400000000)
    (h32 : ¬32 ∣ d)
    (h2187 : ¬2187 ∣ d)
    (h125 : ¬125 ∣ d)
    (h33403 : ¬33403 ∣ d)
    : d ∣ 291600 := by
  have h := dvd_of_four_prime_power_bounds
    (d:=d) (p1:=2) (r1:=16) (v1:=4)
    (p2:=3) (r2:=12) (v2:=6)
    (p3:=5) (r3:=8) (v3:=2)
    (p4:=33403) (r4:=2) (v4:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; exact hR)
    (by norm_num; exact h32)
    (by norm_num; exact h2187)
    (by norm_num; exact h125)
    (by norm_num; exact h33403)
  norm_num at h
  exact h

/-- Resultant support and the exact local exclusions for branch (2,5). -/
theorem branch2_5 (d : ℕ) (hR : d ∣ 42499768578278400000000)
    (h32 : ¬32 ∣ d)
    (h243 : ¬243 ∣ d)
    (h125 : ¬125 ∣ d)
    (h15907 : ¬15907 ∣ d)
    : d ∣ 32400 := by
  have h := dvd_of_four_prime_power_bounds
    (d:=d) (p1:=2) (r1:=16) (v1:=4)
    (p2:=3) (r2:=8) (v2:=4)
    (p3:=5) (r3:=8) (v3:=2)
    (p4:=15907) (r4:=2) (v4:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; exact hR)
    (by norm_num; exact h32)
    (by norm_num; exact h243)
    (by norm_num; exact h125)
    (by norm_num; exact h15907)
  norm_num at h
  exact h

end LcmSix.LocalSupport
