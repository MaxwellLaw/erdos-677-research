/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.HeightIntervals
import LcmSix.HeightGram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Upper bounds on the four displayed Gram determinants

We use the x-normalized canonical pairing on the actual rational elliptic
groups. These determinants refer to the displayed triples. No full-group
generation, lattice-index estimate or rank upper bound is assumed or proved.
-/
namespace LcmSix.RegulatorBounds
open EllipticDuplication EllipticParallelogram GramBounds

/-- Product errors with signed midpoints and nonnegative absolute radii. -/
theorem product_error {x y a b r s : ℝ} (hx : |x-a| ≤ r) (hy : |y-b| ≤ s) :
    |x*y-a*b| ≤ (|a|+r)*(|b|+s)-|a*b| := by
  have hx' : |x| ≤ |a|+r := by
    calc
      _ = |a+(x-a)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hx)
  calc
    _ = |x*(y-b)+(x-a)*b| := by congr 1; ring
    _ ≤ |x*(y-b)|+|(x-a)*b| := abs_add_le _ _
    _ = |x| * |y-b|+|x-a| * |b| := by rw [abs_mul,abs_mul]
    _ ≤ (|a|+r)*s+r * |b| := add_le_add
      (mul_le_mul hx' hy (abs_nonneg _) ((abs_nonneg x).trans hx'))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    _ = _ := by rw [abs_mul]; ring

noncomputable def err3 (a b c r s t : ℝ) : ℝ :=
  (|a|+r)*(|b|+s)*(|c|+t)-|a*b*c|

/-- A three-factor bound valid for all signs and also for repeated entries. -/
theorem triple_error {x y z a b c r s t : ℝ}
    (hx : |x-a| ≤ r) (hy : |y-b| ≤ s) (hz : |z-c| ≤ t) :
    |x*y*z-a*b*c| ≤ err3 a b c r s t := by
  have h := product_error (product_error hx hy) hz
  rw [add_sub_cancel] at h
  exact h

noncomputable def det3 (q : Sym3) : ℝ :=
  q.d1*q.d2*q.d3 + 2*(q.e12*q.e13*q.e23) -
    q.d1*q.e23*q.e23 - q.d2*q.e13*q.e13 - q.d3*q.e12*q.e12

noncomputable def detError (m r : Sym3) : ℝ :=
  err3 m.d1 m.d2 m.d3 r.d1 r.d2 r.d3 +
    2*err3 m.e12 m.e13 m.e23 r.e12 r.e13 r.e23 +
    err3 m.d1 m.e23 m.e23 r.d1 r.e23 r.e23 +
    err3 m.d2 m.e13 m.e13 r.d2 r.e13 r.e13 +
    err3 m.d3 m.e12 m.e12 r.d3 r.e12 r.e12

/-- Bound all five monomials of the symmetric determinant independently. -/
theorem det3_upper {q m r : Sym3} (h : EntryBounds q m r) :
    det3 q ≤ det3 m + detError m r := by
  obtain ⟨h1,h2,h3,h12,h13,h23⟩ := h
  unfold det3 detError
  linarith only [(abs_le.mp (triple_error h1 h2 h3)).2,
    (abs_le.mp (triple_error h12 h13 h23)).2,
    (abs_le.mp (triple_error h1 h23 h23)).1,
    (abs_le.mp (triple_error h2 h13 h13)).1,
    (abs_le.mp (triple_error h3 h12 h12)).1]

/-- Actual Gram matrix in the canonical pairing convention of this project. -/
noncomputable def gram (M : PrimitiveDynamics.Model) [(curve M.a M.b M.c).IsElliptic]
    (P : Fin 3 → (curve M.a M.b M.c).Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => canonicalPairing M (P i) (P j)

/-- Identify the actual determinant with the polynomial in the six heights. -/
theorem gram_det (M : PrimitiveDynamics.Model) [(curve M.a M.b M.c).IsElliptic]
    (P : Fin 3 → (curve M.a M.b M.c).Point) :
    (gram M P).det = det3 (fromHeights
      (canonicalHeight M (P 0)) (canonicalHeight M (P 1)) (canonicalHeight M (P 2))
      (canonicalHeight M (P 0+P 1)) (canonicalHeight M (P 0+P 2))
      (canonicalHeight M (P 1+P 2))) := by
  rw [Matrix.det_fin_three]
  simp only [gram,Matrix.of_apply,canonicalPairing_self]
  rw [canonicalPairing_symm M (P 1) (P 0),canonicalPairing_symm M (P 2) (P 0),
    canonicalPairing_symm M (P 2) (P 1)]
  simp only [HeightGram.pairing_from_sum,det3,fromHeights]
  ring

set_option maxHeartbeats 1000000

/-- Strict x-normalized regulator bound for the displayed subgroup. -/
theorem branch1_2_regulator_lt :
    (gram PrimitiveDynamics.branch1_2 HeightGram.Branch1_2.basis).det < 8/5 := by
  have h := branch1_2_height_entries _ _ _ _ _ _
    HeightIntervals.Branch1_2_P1_height HeightIntervals.Branch1_2_P2_height
    HeightIntervals.Branch1_2_P3_height HeightIntervals.Branch1_2_S12_height
    HeightIntervals.Branch1_2_S13_height HeightIntervals.Branch1_2_S23_height
  rw [gram_det]
  rw [← HeightPoints.Branch1_2.P1_add_P2,← HeightPoints.Branch1_2.P1_add_P3,
    ← HeightPoints.Branch1_2.P2_add_P3] at h
  refine (det3_upper h).trans_lt ?_
  norm_num [det3,detError,err3,branch1_2_midpoint,branch1_2_radius]

/-- Strict x-normalized regulator bound for the displayed subgroup. -/
theorem branch1_5_regulator_lt :
    (gram PrimitiveDynamics.branch1_5 HeightGram.Branch1_5.basis).det < 8/5 := by
  have h := branch1_5_height_entries _ _ _ _ _ _
    HeightIntervals.Branch1_5_P1_height HeightIntervals.Branch1_5_P2_height
    HeightIntervals.Branch1_5_P3_height HeightIntervals.Branch1_5_S12_height
    HeightIntervals.Branch1_5_S13_height HeightIntervals.Branch1_5_S23_height
  rw [gram_det]
  rw [← HeightPoints.Branch1_5.P1_add_P2,← HeightPoints.Branch1_5.P1_add_P3,
    ← HeightPoints.Branch1_5.P2_add_P3] at h
  refine (det3_upper h).trans_lt ?_
  norm_num [det3,detError,err3,branch1_5_midpoint,branch1_5_radius]

/-- Strict x-normalized regulator bound for the displayed subgroup. -/
theorem branch1_10_regulator_lt :
    (gram PrimitiveDynamics.branch1_10 HeightGram.Branch1_10.basis).det < 8/5 := by
  have h := branch1_10_height_entries _ _ _ _ _ _
    HeightIntervals.Branch1_10_P1_height HeightIntervals.Branch1_10_P2_height
    HeightIntervals.Branch1_10_P3_height HeightIntervals.Branch1_10_S12_height
    HeightIntervals.Branch1_10_S13_height HeightIntervals.Branch1_10_S23_height
  rw [gram_det]
  rw [← HeightPoints.Branch1_10.P1_add_P2,← HeightPoints.Branch1_10.P1_add_P3,
    ← HeightPoints.Branch1_10.P2_add_P3] at h
  refine (det3_upper h).trans_lt ?_
  norm_num [det3,detError,err3,branch1_10_midpoint,branch1_10_radius]

/-- Strict x-normalized regulator bound for the displayed subgroup. -/
theorem branch2_5_regulator_lt :
    (gram PrimitiveDynamics.branch2_5 HeightGram.Branch2_5.basis).det < 8/5 := by
  have h := branch2_5_height_entries _ _ _ _ _ _
    HeightIntervals.Branch2_5_P1_height HeightIntervals.Branch2_5_P2_height
    HeightIntervals.Branch2_5_P3_height HeightIntervals.Branch2_5_S12_height
    HeightIntervals.Branch2_5_S13_height HeightIntervals.Branch2_5_S23_height
  rw [gram_det]
  rw [← HeightPoints.Branch2_5.P1_add_P2,← HeightPoints.Branch2_5.P1_add_P3,
    ← HeightPoints.Branch2_5.P2_add_P3] at h
  refine (det3_upper h).trans_lt ?_
  norm_num [det3,detError,err3,branch2_5_midpoint,branch2_5_radius]

end LcmSix.RegulatorBounds
