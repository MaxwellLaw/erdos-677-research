/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.EllipticDuplication
import LcmSix.StrongGcd

/-!
# Stronger actual-point height tails from rational-point gcd bounds

A uniform divisor bound on actual rational points sharpens the existing
quartic height defect. The canonical height remains the already constructed
limit along the actual Mathlib group-doubling orbit. The generic statements
retain the divisor premise explicitly; the concrete applications discharge it.
-/

namespace LcmSix.StrongHeight
open EllipticDuplication

/-- A positive uniform gcd bound on actual points sharpens the lower side of the
one-step height estimate, including the point at infinity. -/
theorem naiveHeight_defect_of_gcd_bound (M : PrimitiveDynamics.Model) (D : ℕ)
    (hD : 0<D)
    (hg : ∀ P : (curve M.a M.b M.c).Point, M.divisor (primitiveRep P) ∣ D)
    (P : (curve M.a M.b M.c).Point) :
    -Real.log (32*(D:ℝ)) ≤ naiveHeight (P+P)-4*naiveHeight P ∧
      naiveHeight (P+P)-4*naiveHeight P ≤ Real.log M.C := by
  have hd : (1:ℝ) ≤ M.divisor (primitiveRep P) := by
    exact_mod_cast M.divisor_pos (primitiveRep P)
  have hdD : (M.divisor (primitiveRep P):ℝ) ≤ D := by
    exact_mod_cast Nat.le_of_dvd hD (hg P)
  have ht :
      -Real.log (32*(D:ℝ)) ≤
        PrimitiveDynamics.height (M.step (primitiveRep P))-
          4*PrimitiveDynamics.height (primitiveRep P) ∧
      PrimitiveDynamics.height (M.step (primitiveRep P))-
          4*PrimitiveDynamics.height (primitiveRep P) ≤ Real.log M.C := by
    dsimp only [PrimitiveDynamics.height]
    rw [M.size_step]
    simpa only [PrimitiveDynamics.size] using
      DuplicationBounds.logarithmic_defect
        (PrimitiveDynamics.size_pos (primitiveRep P)) hd hdD M.C_pos M.upper
        (M.lower (primitiveRep P).p (primitiveRep P).q)
  rw [height_eq_of_represents (step_represents M (primitiveRep_represents P)),
    height_eq_of_represents (primitiveRep_represents P)] at ht
  exact ht

/-- Every actual group-doubling iterate gives an enclosure with the uniform
rational-point divisor bound instead of the coarse resultant bound. -/
theorem canonical_enclosure_of_gcd_bound (M : PrimitiveDynamics.Model) (D : ℕ)
    (hD : 0<D)
    (hg : ∀ P : (curve M.a M.b M.c).Point, M.divisor (primitiveRep P) ∣ D)
    (P : (curve M.a M.b M.c).Point) (N : ℕ) :
    (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) -
        (1/4:ℝ)^N*Real.log (32*(D:ℝ))/3 ≤ canonicalHeight M P ∧
      canonicalHeight M P ≤
        (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) +
          (1/4:ℝ)^N*Real.log M.C/3 := by
  have he := CanonicalLimit.limit_tail_bounds
    (fun n => naiveHeight ((fun Q : (curve M.a M.b M.c).Point => Q+Q)^[n] P))
    (-Real.log (32*(D:ℝ))) (Real.log M.C)
    (fun n => by
      simpa only [Function.iterate_succ_apply'] using
        (naiveHeight_defect_of_gcd_bound M D hD hg
          ((fun Q => Q+Q)^[n] P)).1)
    (fun n => by
      simpa only [Function.iterate_succ_apply'] using
        (naiveHeight_defect_of_gcd_bound M D hD hg
          ((fun Q => Q+Q)^[n] P)).2) N
  simpa only [CanonicalLimit.normalized, canonicalHeight, CanonicalLimit.canonical,
    mul_neg, neg_div, sub_eq_add_neg] using he

/-- The zero-iterate consequence is a global lower bound on the canonical
height of every actual rational group point. -/
theorem canonical_lower_of_gcd_bound (M : PrimitiveDynamics.Model) (D : ℕ)
    (hD : 0<D)
    (hg : ∀ P : (curve M.a M.b M.c).Point, M.divisor (primitiveRep P) ∣ D)
    (P : (curve M.a M.b M.c).Point) :
    naiveHeight P-Real.log (32*(D:ℝ))/3 ≤ canonicalHeight M P := by
  simpa only [pow_zero, Function.iterate_zero_apply, one_mul] using
    (canonical_enclosure_of_gcd_bound M D hD hg P 0).1


/-- Strong two-sided tail for every actual point and every doubling iterate. -/
theorem branch1_2_enclosure
    (P : (curve PrimitiveDynamics.branch1_2.a PrimitiveDynamics.branch1_2.b
      PrimitiveDynamics.branch1_2.c).Point) (N : ℕ) :
    (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) -
        (1/4:ℝ)^N*Real.log 4608/3 ≤ canonicalHeight PrimitiveDynamics.branch1_2 P ∧
      canonicalHeight PrimitiveDynamics.branch1_2 P ≤
        (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) +
          (1/4:ℝ)^N*Real.log 7488/3 := by
  have h := canonical_enclosure_of_gcd_bound PrimitiveDynamics.branch1_2 144
    (by decide) StrongGcd.branch1_2_divisor_dvd P N
  norm_num only [PrimitiveDynamics.branch1_2] at h
  exact h

/-- Strong zero-iterate lower bound for every actual rational group point. -/
theorem branch1_2_lower
    (P : (curve PrimitiveDynamics.branch1_2.a PrimitiveDynamics.branch1_2.b
      PrimitiveDynamics.branch1_2.c).Point) :
    naiveHeight P-Real.log 4608/3 ≤ canonicalHeight PrimitiveDynamics.branch1_2 P := by
  simpa only [pow_zero, Function.iterate_zero_apply, one_mul] using
    (branch1_2_enclosure P 0).1

/-- Strong two-sided tail for every actual point and every doubling iterate. -/
theorem branch1_5_enclosure
    (P : (curve PrimitiveDynamics.branch1_5.a PrimitiveDynamics.branch1_5.b
      PrimitiveDynamics.branch1_5.c).Point) (N : ℕ) :
    (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) -
        (1/4:ℝ)^N*Real.log 460800/3 ≤ canonicalHeight PrimitiveDynamics.branch1_5 P ∧
      canonicalHeight PrimitiveDynamics.branch1_5 P ≤
        (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) +
          (1/4:ℝ)^N*Real.log 250225/3 := by
  have h := canonical_enclosure_of_gcd_bound PrimitiveDynamics.branch1_5 14400
    (by decide) StrongGcd.branch1_5_divisor_dvd P N
  norm_num only [PrimitiveDynamics.branch1_5] at h
  exact h

/-- Strong zero-iterate lower bound for every actual rational group point. -/
theorem branch1_5_lower
    (P : (curve PrimitiveDynamics.branch1_5.a PrimitiveDynamics.branch1_5.b
      PrimitiveDynamics.branch1_5.c).Point) :
    naiveHeight P-Real.log 460800/3 ≤ canonicalHeight PrimitiveDynamics.branch1_5 P := by
  simpa only [pow_zero, Function.iterate_zero_apply, one_mul] using
    (branch1_5_enclosure P 0).1

/-- Strong two-sided tail for every actual point and every doubling iterate. -/
theorem branch1_10_enclosure
    (P : (curve PrimitiveDynamics.branch1_10.a PrimitiveDynamics.branch1_10.b
      PrimitiveDynamics.branch1_10.c).Point) (N : ℕ) :
    (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) -
        (1/4:ℝ)^N*Real.log 9331200/3 ≤ canonicalHeight PrimitiveDynamics.branch1_10 P ∧
      canonicalHeight PrimitiveDynamics.branch1_10 P ≤
        (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) +
          (1/4:ℝ)^N*Real.log 3061008/3 := by
  have h := canonical_enclosure_of_gcd_bound PrimitiveDynamics.branch1_10 291600
    (by decide) StrongGcd.branch1_10_divisor_dvd P N
  norm_num only [PrimitiveDynamics.branch1_10] at h
  exact h

/-- Strong zero-iterate lower bound for every actual rational group point. -/
theorem branch1_10_lower
    (P : (curve PrimitiveDynamics.branch1_10.a PrimitiveDynamics.branch1_10.b
      PrimitiveDynamics.branch1_10.c).Point) :
    naiveHeight P-Real.log 9331200/3 ≤ canonicalHeight PrimitiveDynamics.branch1_10 P := by
  simpa only [pow_zero, Function.iterate_zero_apply, one_mul] using
    (branch1_10_enclosure P 0).1

/-- Strong two-sided tail for every actual point and every doubling iterate. -/
theorem branch2_5_enclosure
    (P : (curve PrimitiveDynamics.branch2_5.a PrimitiveDynamics.branch2_5.b
      PrimitiveDynamics.branch2_5.c).Point) (N : ℕ) :
    (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) -
        (1/4:ℝ)^N*Real.log 1036800/3 ≤ canonicalHeight PrimitiveDynamics.branch2_5 P ∧
      canonicalHeight PrimitiveDynamics.branch2_5 P ≤
        (1/4:ℝ)^N * naiveHeight ((fun Q => Q+Q)^[N] P) +
          (1/4:ℝ)^N*Real.log 2801808/3 := by
  have h := canonical_enclosure_of_gcd_bound PrimitiveDynamics.branch2_5 32400
    (by decide) StrongGcd.branch2_5_divisor_dvd P N
  norm_num only [PrimitiveDynamics.branch2_5] at h
  exact h

/-- Strong zero-iterate lower bound for every actual rational group point. -/
theorem branch2_5_lower
    (P : (curve PrimitiveDynamics.branch2_5.a PrimitiveDynamics.branch2_5.b
      PrimitiveDynamics.branch2_5.c).Point) :
    naiveHeight P-Real.log 1036800/3 ≤ canonicalHeight PrimitiveDynamics.branch2_5 P := by
  simpa only [pow_zero, Function.iterate_zero_apply, one_mul] using
    (branch2_5_enclosure P 0).1

end LcmSix.StrongHeight
