/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.MinimumBox
import LcmSix.MinimumHeightBounds
import LcmSix.EllipticParallelogram

/-!
# A uniform positive height gap and absence of rational torsion

The numerical box is exhaustive because of the actual-point local gcd
bound and the square-denominator theorem. The second iterate is evaluated
on every box input, so no enumeration of possible y-coordinates is needed.
-/

namespace LcmSix.MinimumHeight
open EllipticDuplication MinimumHeightBounds

/-- The integer two-step test computes the size of the primitive representative
of the actual second group double. -/
theorem size_after_two (M : PrimitiveDynamics.Model) (T : PrimitiveDynamics.Point)
    (X : ℤ) (Z : ℕ) (hp : T.p=X) (hq : T.q=(Z:ℤ)^2) :
    PrimitiveDynamics.size (M.step^[2] T) = (MinimumBox.size2 M.a M.b M.c X Z : ℝ) := by
  rw [← size_cast,← hp]
  unfold MinimumBox.size2
  rw [← hq]
  rfl

/-- The two cutoff inequalities and a finite box certificate give a height
gap for every nonidentity rational point, including points outside any
specified subgroup. -/
theorem minimum_of_box (M : PrimitiveDynamics.Model) (g B K : ℕ)
    (hg : 0<g) (hb : 0<B) (hk : B<(K+1)^2)
    (hcut : 1000*(32*g) ≤ 729*B^3)
    (hd : ∀ P : (curve M.a M.b M.c).Point, M.divisor (primitiveRep P) ∣ g)
    (hbox : MinimumBox.Checked M.a M.b M.c (32*(g:ℤ)) B K)
    (P : (curve M.a M.b M.c).Point) (hne : P≠0) :
    (1/10:ℝ)<canonicalHeight M P := by
  by_contra! hsmall
  have hdpos : 0<32*g := by omega
  have hzero := StrongHeight.canonical_lower_of_gcd_bound M g hg hd P
  rw [← height_eq_of_represents (primitiveRep_represents P)] at hzero
  have hsize : PrimitiveDynamics.size (primitiveRep P) < B := by
    apply small_log_box hb hdpos hcut
    push_cast
    exact hzero.trans hsmall
  obtain ⟨X,Z,hx,hx',hz,hz',hp,hq⟩ := coordinates M B K hk P hne hsize
  have hgap := MinimumBox.gap_of_checked hbox X Z hx hx' hz hz'
  have htwo := (StrongHeight.canonical_enclosure_of_gcd_bound M g hg hd P 2).1
  rw [← height_eq_of_represents (iterate_represents M (primitiveRep_represents P) 2),
    PrimitiveDynamics.height, size_after_two M _ X Z hp hq] at htwo
  apply (not_lt_of_ge hsmall)
  apply two_step_gap (N := (MinimumBox.size2 M.a M.b M.c X Z:ℝ)) hdpos
  · exact_mod_cast hgap
  · push_cast
    exact htwo

/-- A positive gap and the actual quadratic height imply injectivity of
multiplication at zero for every positive natural multiplier. -/
theorem no_torsion_of_minimum (M : PrimitiveDynamics.Model)
    [(curve M.a M.b M.c).IsElliptic]
    (hmin : ∀ P : (curve M.a M.b M.c).Point, P≠0 → (1/10:ℝ)<canonicalHeight M P)
    (n : ℕ) (hn : 0<n) (P : (curve M.a M.b M.c).Point) (he : n • P=0) : P=0 := by
  by_contra hp
  have hpos : 0<canonicalHeight M P := lt_trans (by norm_num) (hmin P hp)
  have hzero : canonicalHeight M 0=0 := by
    have hz := canonicalHeight_double M 0
    rw [zero_add] at hz
    linarith
  have h := EllipticParallelogram.canonical_zsmul M (n:ℤ) P
  rw [natCast_zsmul,he,hzero,Int.cast_natCast] at h
  exact (ne_of_gt (by positivity : 0<(n:ℝ)^2*canonicalHeight M P)) h.symm

/-- Global x-normalized canonical height gap on all nonzero rational points. -/
theorem branch1_2_minimum
    (P : (curve PrimitiveDynamics.branch1_2.a PrimitiveDynamics.branch1_2.b PrimitiveDynamics.branch1_2.c).Point)
    (hne : P≠0) : (1/10:ℝ)<canonicalHeight PrimitiveDynamics.branch1_2 P :=
  minimum_of_box PrimitiveDynamics.branch1_2 144 19 4 (by decide) (by decide)
    (by decide) (by decide) StrongGcd.branch1_2_divisor_dvd MinimumBox.checked1_2 P hne

/-- The corresponding torsion-freeness input for saturation. -/
theorem branch1_2_no_torsion (n : ℕ) (hn : 0<n)
    (P : (curve PrimitiveDynamics.branch1_2.a PrimitiveDynamics.branch1_2.b PrimitiveDynamics.branch1_2.c).Point)
    (he : n • P=0) : P=0 :=
  no_torsion_of_minimum PrimitiveDynamics.branch1_2 branch1_2_minimum n hn P he

/-- Global x-normalized canonical height gap on all nonzero rational points. -/
theorem branch1_5_minimum
    (P : (curve PrimitiveDynamics.branch1_5.a PrimitiveDynamics.branch1_5.b PrimitiveDynamics.branch1_5.c).Point)
    (hne : P≠0) : (1/10:ℝ)<canonicalHeight PrimitiveDynamics.branch1_5 P :=
  minimum_of_box PrimitiveDynamics.branch1_5 14400 86 9 (by decide) (by decide)
    (by decide) (by decide) StrongGcd.branch1_5_divisor_dvd MinimumBox.checked1_5 P hne

/-- The corresponding torsion-freeness input for saturation. -/
theorem branch1_5_no_torsion (n : ℕ) (hn : 0<n)
    (P : (curve PrimitiveDynamics.branch1_5.a PrimitiveDynamics.branch1_5.b PrimitiveDynamics.branch1_5.c).Point)
    (he : n • P=0) : P=0 :=
  no_torsion_of_minimum PrimitiveDynamics.branch1_5 branch1_5_minimum n hn P he

/-- Global x-normalized canonical height gap on all nonzero rational points. -/
theorem branch1_10_minimum
    (P : (curve PrimitiveDynamics.branch1_10.a PrimitiveDynamics.branch1_10.b PrimitiveDynamics.branch1_10.c).Point)
    (hne : P≠0) : (1/10:ℝ)<canonicalHeight PrimitiveDynamics.branch1_10 P :=
  minimum_of_box PrimitiveDynamics.branch1_10 291600 234 15 (by decide) (by decide)
    (by decide) (by decide) StrongGcd.branch1_10_divisor_dvd MinimumBox.checked1_10 P hne

/-- The corresponding torsion-freeness input for saturation. -/
theorem branch1_10_no_torsion (n : ℕ) (hn : 0<n)
    (P : (curve PrimitiveDynamics.branch1_10.a PrimitiveDynamics.branch1_10.b PrimitiveDynamics.branch1_10.c).Point)
    (he : n • P=0) : P=0 :=
  no_torsion_of_minimum PrimitiveDynamics.branch1_10 branch1_10_minimum n hn P he

/-- Global x-normalized canonical height gap on all nonzero rational points. -/
theorem branch2_5_minimum
    (P : (curve PrimitiveDynamics.branch2_5.a PrimitiveDynamics.branch2_5.b PrimitiveDynamics.branch2_5.c).Point)
    (hne : P≠0) : (1/10:ℝ)<canonicalHeight PrimitiveDynamics.branch2_5 P :=
  minimum_of_box PrimitiveDynamics.branch2_5 32400 113 10 (by decide) (by decide)
    (by decide) (by decide) StrongGcd.branch2_5_divisor_dvd MinimumBox.checked2_5 P hne

/-- The corresponding torsion-freeness input for saturation. -/
theorem branch2_5_no_torsion (n : ℕ) (hn : 0<n)
    (P : (curve PrimitiveDynamics.branch2_5.a PrimitiveDynamics.branch2_5.b PrimitiveDynamics.branch2_5.c).Point)
    (he : n • P=0) : P=0 :=
  no_torsion_of_minimum PrimitiveDynamics.branch2_5 branch2_5_minimum n hn P he

end LcmSix.MinimumHeight
