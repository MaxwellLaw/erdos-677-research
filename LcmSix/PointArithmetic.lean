/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.EllipticDuplication
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic

/-! Integer square witnesses for rational points on integral monic cubics.
These arithmetic facts feed the local gcd proof; they do not assert a
complete Mordell--Weil group or an LCM noncollision endpoint. -/
namespace LcmSix.PointArithmetic

/-- Clearing a cubic by q^4 gives an integer square, without a square-denominator hypothesis. -/
theorem cleared_square {a b c p q : ℤ} {x y : ℚ}
    (hx : (p : ℚ)=x*q) (hy : y^2=x^3+a*x^2+b*x+c) :
    IsSquare (q*(p^3+a*p^2*q+b*p*q^2+c*q^3)) := by
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨y*(q : ℚ)^2,?_⟩
  push_cast
  rw [hx]
  calc
    _ = (q : ℚ)^4*(x^3+a*x^2+b*x+c) := by ring
    _ = (q : ℚ)^4*y^2 := by rw [← hy]
    _ = _ := by ring

/-- Every affine rational point on an integral monic cubic supplies the local-square witness. -/
theorem numerator_denominator_square (a b c : ℤ) (x y : ℚ)
    (hy : y^2=x^3+a*x^2+b*x+c) :
    IsSquare ((x.den : ℤ)*(x.num^3+a*x.num^2*x.den+
      b*x.num*(x.den : ℤ)^2+c*(x.den : ℤ)^3)) := by
  have hx : (x.num : ℚ)=x*(x.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  exact cleared_square hx hy

/-- The homogeneous cubic numerator stays coprime to the reduced denominator. -/
theorem numerator_coprime (a b c : ℤ) (x : ℚ) :
    IsCoprime (x.den : ℤ) (x.num^3+a*x.num^2*x.den+
      b*x.num*(x.den : ℤ)^2+c*(x.den : ℤ)^3) := by
  have h := (x.isCoprime_num_den.symm.pow_right (n:=3)).add_mul_right_right
    (a*x.num^2+b*x.num*x.den+c*(x.den : ℤ)^2)
  have he : x.num^3+a*x.num^2*x.den+b*x.num*(x.den : ℤ)^2+c*(x.den : ℤ)^3 =
      x.num^3+(a*x.num^2+b*x.num*x.den+c*(x.den : ℤ)^2)*(x.den : ℤ) := by ring
  rw [he]
  exact h

/-- The reduced denominator of x is a square, using integer coprime products. -/
theorem denominator_isSquare (a b c : ℤ) (x y : ℚ)
    (hy : y^2=x^3+a*x^2+b*x+c) : IsSquare x.den := by
  obtain ⟨Y,hY⟩ := numerator_denominator_square a b c x y hy
  have hc := Int.isCoprime_iff_gcd_eq_one.mp (numerator_coprime a b c x)
  obtain ⟨z,hz|hz⟩ := Int.sq_of_gcd_eq_one hc (by simpa only [pow_two] using hY)
  · apply Int.isSquare_natCast_iff.mp
    exact ⟨z,by simpa only [pow_two] using hz⟩
  · have hp : (0 : ℤ)<x.den := by exact_mod_cast x.den_pos
    have hn := sq_nonneg z
    omega

end LcmSix.PointArithmetic
