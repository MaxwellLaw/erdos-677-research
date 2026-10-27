/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.LocalNormalization
import LcmSix.LocalPrimeBridge
import LcmSix.LocalSupport

/-!
# Strong gcd bounds for every rational point of the four actual curves

The local square witness is derived from the actual curve equation, including
infinity. Local residue certificates and the global Bezout support then give
the divisibility bounds used by the small-height proof. This is not a proof
of full Mordell--Weil generation or of the LCM noncollision endpoint.
-/
namespace LcmSix.StrongGcd
open HeightCertificates
open EllipticDuplication

/-- Every actual point supplies the square condition in its primitive chart. -/
theorem primitiveRep_square (a b c : ℤ) (P : (curve a b c).Point) :
    IsSquare ((primitiveRep P).q*((primitiveRep P).p^3+a*(primitiveRep P).p^2*(primitiveRep P).q+
      b*(primitiveRep P).p*(primitiveRep P).q^2+c*(primitiveRep P).q^3)) := by
  cases P with
  | zero => simp [primitiveRep]
  | some x y hp =>
    exact PointArithmetic.numerator_denominator_square a b c x y
      ((equation_iff a b c x y).mp hp.1)

/-- The integer gcd has precisely the divisibilities needed by the local lemmas. -/
theorem gcd_dvd_FG (M : PrimitiveDynamics.Model) (T : PrimitiveDynamics.Point)
    (e : ℕ) (he : e ∣ M.divisor T) :
    (e:ℤ) ∣ HeightCertificates.F M.a M.b M.c T.p T.q ∧
    (e:ℤ) ∣ HeightCertificates.G M.a M.b M.c T.p T.q := by
  have he' : (e:ℤ) ∣ (M.divisor T:ℤ) := by exact_mod_cast he
  exact ⟨he'.trans (Int.gcd_dvd_left _ _),he'.trans (Int.gcd_dvd_right _ _)⟩

/-- Unconditional strong divisor bound for every point of branch 1_2. -/
theorem branch1_2_divisor_dvd
    (P : (curve PrimitiveDynamics.branch1_2.a PrimitiveDynamics.branch1_2.b
      PrimitiveDynamics.branch1_2.c).Point) :
    PrimitiveDynamics.branch1_2.divisor (primitiveRep P) ∣ 144 := by
  let M := PrimitiveDynamics.branch1_2
  let T := primitiveRep P
  have hs := primitiveRep_square M.a M.b M.c P
  have hR : M.divisor T ∣ 47362584674304 := by
    have h := M.divisor_dvd T
    change (M.divisor T:ℤ) ∣ (47362584674304:ℤ) at h
    exact_mod_cast h
  have hn32 : ¬ 32 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 32 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 32 T.coprime hs
      LocalSmall.Branch1_2.mod32 hf hg
  have hn27 : ¬ 27 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 27 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 27 T.coprime hs
      LocalSmall.Branch1_2.mod27 hf hg
  have hn29 : ¬ 29 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 29 he
    exact LocalPrimeBridge.exclude_large M.a M.b M.c T.p T.q 29 (by norm_num) T.coprime hs
      LocalPrime.branch1_2_29 hf hg
  have hn103 : ¬ 103 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 103 he
    exact LocalPrimeBridge.exclude_large M.a M.b M.c T.p T.q 103 (by norm_num) T.coprime hs
      LocalPrime.branch1_2_103 hf hg
  exact LocalSupport.branch1_2 (M.divisor T) hR hn32 hn27 hn29 hn103

/-- Unconditional strong divisor bound for every point of branch 1_5. -/
theorem branch1_5_divisor_dvd
    (P : (curve PrimitiveDynamics.branch1_5.a PrimitiveDynamics.branch1_5.b
      PrimitiveDynamics.branch1_5.c).Point) :
    PrimitiveDynamics.branch1_5.divisor (primitiveRep P) ∣ 14400 := by
  let M := PrimitiveDynamics.branch1_5
  let T := primitiveRep P
  have hs := primitiveRep_square M.a M.b M.c P
  have hR : M.divisor T ∣ 239541243494400000000 := by
    have h := M.divisor_dvd T
    change (M.divisor T:ℤ) ∣ (239541243494400000000:ℤ) at h
    exact_mod_cast h
  have hn128 : ¬ 128 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 128 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 128 T.coprime hs
      LocalSmall.Branch1_5.mod128 hf hg
  have hn27 : ¬ 27 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 27 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 27 T.coprime hs
      LocalSmall.Branch1_5.mod27 hf hg
  have hn125 : ¬ 125 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 125 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 125 T.coprime hs
      LocalSmall.Branch1_5.mod125 hf hg
  have hn2687 : ¬ 2687 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 2687 he
    exact LocalPrimeBridge.exclude_large M.a M.b M.c T.p T.q 2687 (by norm_num) T.coprime hs
      LocalPrime.branch1_5_2687 hf hg
  exact LocalSupport.branch1_5 (M.divisor T) hR hn128 hn27 hn125 hn2687

/-- Unconditional strong divisor bound for every point of branch 1_10. -/
theorem branch1_10_divisor_dvd
    (P : (curve PrimitiveDynamics.branch1_10.a PrimitiveDynamics.branch1_10.b
      PrimitiveDynamics.branch1_10.c).Point) :
    PrimitiveDynamics.branch1_10.divisor (primitiveRep P) ∣ 291600 := by
  let M := PrimitiveDynamics.branch1_10
  let T := primitiveRep P
  have hs := primitiveRep_square M.a M.b M.c P
  have hR : M.divisor T ∣ 15179797184495846400000000 := by
    have h := M.divisor_dvd T
    change (M.divisor T:ℤ) ∣ (15179797184495846400000000:ℤ) at h
    exact_mod_cast h
  have hn32 : ¬ 32 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 32 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 32 T.coprime hs
      LocalSmall.Branch1_10.mod32 hf hg
  have hn2187 : ¬ 2187 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 2187 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 2187 T.coprime hs
      LocalSmall.Branch1_10.mod2187 hf hg
  have hn125 : ¬ 125 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 125 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 125 T.coprime hs
      LocalSmall.Branch1_10.mod125 hf hg
  have hn33403 : ¬ 33403 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 33403 he
    exact LocalPrimeBridge.exclude_large M.a M.b M.c T.p T.q 33403 (by norm_num) T.coprime hs
      LocalPrime.branch1_10_33403 hf hg
  exact LocalSupport.branch1_10 (M.divisor T) hR hn32 hn2187 hn125 hn33403

/-- Unconditional strong divisor bound for every point of branch 2_5. -/
theorem branch2_5_divisor_dvd
    (P : (curve PrimitiveDynamics.branch2_5.a PrimitiveDynamics.branch2_5.b
      PrimitiveDynamics.branch2_5.c).Point) :
    PrimitiveDynamics.branch2_5.divisor (primitiveRep P) ∣ 32400 := by
  let M := PrimitiveDynamics.branch2_5
  let T := primitiveRep P
  have hs := primitiveRep_square M.a M.b M.c P
  have hR : M.divisor T ∣ 42499768578278400000000 := by
    have h := M.divisor_dvd T
    change (M.divisor T:ℤ) ∣ (42499768578278400000000:ℤ) at h
    exact_mod_cast h
  have hn32 : ¬ 32 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 32 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 32 T.coprime hs
      LocalSmall.Branch2_5.mod32 hf hg
  have hn243 : ¬ 243 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 243 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 243 T.coprime hs
      LocalSmall.Branch2_5.mod243 hf hg
  have hn125 : ¬ 125 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 125 he
    exact LocalNormalization.exclude_small M.a M.b M.c T.p T.q 125 T.coprime hs
      LocalSmall.Branch2_5.mod125 hf hg
  have hn15907 : ¬ 15907 ∣ M.divisor T := by
    intro he
    obtain ⟨hf,hg⟩ := gcd_dvd_FG M T 15907 he
    exact LocalPrimeBridge.exclude_large M.a M.b M.c T.p T.q 15907 (by norm_num) T.coprime hs
      LocalPrime.branch2_5_15907 hf hg
  exact LocalSupport.branch2_5 (M.divisor T) hR hn32 hn243 hn125 hn15907

end LcmSix.StrongGcd
