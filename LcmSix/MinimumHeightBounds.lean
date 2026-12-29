/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.StrongHeight

/-!
# Cutting the small-height problem down to primitive coordinates

The two logarithmic comparisons use exact integer inequalities. The second
test uses two actual group doublings and the sharper local height tail.
-/

namespace LcmSix.MinimumHeightBounds
open EllipticDuplication

/-- The elementary strict inequality controlling the first height cutoff. -/
theorem log_ten_ninths : (1/10:ℝ) < Real.log (10/9) := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<9/10) (by norm_num)
  rw [show (10/9:ℝ)=(9/10:ℝ)⁻¹ by norm_num,Real.log_inv]
  linarith

/-- From the lower height tail to a finite coordinate box, with no real rounding. -/
theorem small_log_box {N : ℝ} {B D : ℕ} (hB : 0<B) (hD : 0<D)
    (hpoly : 1000*D ≤ 729*B^3)
    (hsmall : Real.log N - Real.log D/3 ≤ (1/10:ℝ)) : N < B := by
  have hb : (0:ℝ)<B := by exact_mod_cast hB
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hpoly' : 1000*(D:ℝ) ≤ 729*(B:ℝ)^3 := by exact_mod_cast hpoly
  have hle : (10/9:ℝ)^3*D ≤ (B:ℝ)^3 := by linarith
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) hd.ne',Real.log_pow,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  by_contra! h
  linarith [Real.log_le_log hb h,log_ten_ninths]

/-- A purely integral size gap at the second iterate forces the required strict height. -/
theorem two_step_gap {N H : ℝ} {D : ℕ} (hD : 0<D)
    (hgap : 1024*(D:ℝ) < N^3)
    (hlower : (1/4:ℝ)^2 * Real.log N - (1/4:ℝ)^2*Real.log D/3 ≤ H) :
    (1/10:ℝ)<H := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hle : (2:ℝ)^10*D < N^3 := by norm_num; exact hgap
  have hlog := Real.log_lt_log (by positivity) hle
  rw [Real.log_mul (by positivity) hd.ne', Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  linarith

/-- Integer size of a primitive pair agrees with the real size in the height definition. -/
theorem size_cast (T : PrimitiveDynamics.Point) :
    ((max |T.p| |T.q| : ℤ) : ℝ) = PrimitiveDynamics.size T := by
  simp only [PrimitiveDynamics.size, Int.cast_max, Int.cast_abs]

/-- A bound for the primitive x-pair is enough to obtain the square-denominator box.
The hypothesis excluding the identity is used only to enter the finite chart. -/
theorem coordinates (M : PrimitiveDynamics.Model) (B K : ℕ)
    (hK : B < (K+1)^2)
    (P : (curve M.a M.b M.c).Point) (hne : P≠0)
    (hsize : PrimitiveDynamics.size (primitiveRep P) < B) :
    ∃ X : ℤ, ∃ Z : ℕ, -(B:ℤ)≤X ∧ X≤B ∧ 0<Z ∧ Z≤K ∧
      (primitiveRep P).p=X ∧ (primitiveRep P).q=(Z:ℤ)^2 := by
  cases P with
  | zero => exact (hne rfl).elim
  | some x y hp =>
    have hy := (equation_iff M.a M.b M.c x y).mp hp.1
    obtain ⟨Z,hZ⟩ := PointArithmetic.denominator_isSquare M.a M.b M.c x y hy
    have hz : x.den=Z^2 := by simpa only [pow_two] using hZ
    rw [← size_cast] at hsize
    have hs : max |x.num| |(x.den:ℤ)| < (B:ℤ) := by
      change ((max |x.num| |(x.den:ℤ)| : ℤ) : ℝ) < (B:ℝ) at hsize
      exact_mod_cast hsize
    have hx := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hs)
    have hq := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hs)).2
    have hz0 : 0<Z := Nat.pos_of_ne_zero (by intro he; simp [he] at hz)
    have hzK : Z≤K := by
      by_contra! h
      have hpow : (K+1)^2 ≤ Z^2 := Nat.pow_le_pow_left h _
      omega
    refine ⟨x.num,Z,hx.1.le,hx.2.le,hz0,hzK,rfl,?_⟩
    change (x.den:ℤ)=(Z:ℤ)^2
    rw [hz,Nat.cast_pow]

end LcmSix.MinimumHeightBounds
