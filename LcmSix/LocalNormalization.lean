/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.PointArithmetic
import LcmSix.LocalSmall
import LcmSix.LocalPrime
import Mathlib.Data.ZMod.Units

/-!
# Passing primitive rational coordinates to the local square certificates

The denominator is proved to be a unit in the residue ring. No cancellation
from nonzeroness in a composite residue ring is used.
-/
namespace LcmSix.LocalNormalization
open HeightCertificates

/-- The quartic numerator is coprime to the primitive denominator. -/
theorem F_coprime_q (a b c p q : ℤ) (hc : IsCoprime p q) :
    IsCoprime (F a b c p q) q := by
  have h := hc.pow_left (m := 4)
  have h' := h.add_mul_right_left (-2*b*p^2*q-8*c*p*q^2+(b^2-4*a*c)*q^3)
  have he : F a b c p q = p^4+(-2*b*p^2*q-8*c*p*q^2+(b^2-4*a*c)*q^3)*q := by
    unfold F homogeneousQuartic
    ring
  rw [he]
  exact h'

/-- A modulus dividing F is coprime to q, even when it is a prime power. -/
theorem denominator_unit (a b c p q : ℤ) (M : ℕ) (hc : IsCoprime p q)
    (hF : (M:ℤ) ∣ F a b c p q) : IsUnit (q : ZMod M) :=
  (ZMod.coe_int_isUnit_iff_isCoprime q M).mpr
    ((F_coprime_q a b c p q hc).of_isCoprime_of_dvd_left hF)

/-- Algebraic normalization using an explicit inverse, valid in any ring. -/
theorem normalize {R : Type*} [CommRing R] (a b c p q w t : R)
    (ht : q*t=1) (hw : w^2=q*(p^3+a*p^2*q+b*p*q^2+c*q^3)) :
    (w*t^2)^2=LocalSmall.f a b c (p*t) ∧
    t^4*(p^4-2*b*p^2*q^2-8*c*p*q^3+(b^2-4*a*c)*q^4)=
      LocalSmall.Funit a b c (p*t) ∧
    t^4*(4*(p^3*q+a*p^2*q^2+b*p*q^3+c*q^4))=
      LocalSmall.Gunit a b c (p*t) := by
  constructor
  · calc
      _ = t^4*w^2 := by ring
      _ = t^4*(q*(p^3+a*p^2*q+b*p*q^2+c*q^3)) := by rw [hw]
      _ = (p*t)^3*(q*t)+a*(p*t)^2*(q*t)^2+b*(p*t)*(q*t)^3+c*(q*t)^4 := by ring
      _ = _ := by rw [ht]; simp [LocalSmall.f]
  constructor
  · calc
      _ = (p*t)^4-2*b*(p*t)^2*(q*t)^2-8*c*(p*t)*(q*t)^3+
          (b^2-4*a*c)*(q*t)^4 := by ring
      _ = _ := by rw [ht]; simp [LocalSmall.Funit]
  · calc
      _ = 4*((p*t)^3*(q*t)+a*(p*t)^2*(q*t)^2+b*(p*t)*(q*t)^3+c*(q*t)^4) := by ring
      _ = _ := by rw [ht]; simp [LocalSmall.Gunit,LocalSmall.f]

/-- Local points obtained by genuine unit normalization of a square witness. -/
theorem local_point (a b c p q : ℤ) (M : ℕ)
    (hu : IsUnit (q : ZMod M))
    (hs : IsSquare (q*(p^3+a*p^2*q+b*p*q^2+c*q^3))) :
    ∃ x y : ZMod M, y^2=LocalSmall.f (a:ZMod M) b c x ∧
      (q:ZMod M)⁻¹^4*(F a b c p q : ℤ)=LocalSmall.Funit (a:ZMod M) b c x ∧
      (q:ZMod M)⁻¹^4*(G a b c p q : ℤ)=LocalSmall.Gunit (a:ZMod M) b c x := by
  obtain ⟨w,hw⟩ := hs
  have hw' : (w:ZMod M)^2=(q:ZMod M)*((p:ZMod M)^3+a*(p:ZMod M)^2*q+
      b*(p:ZMod M)*(q:ZMod M)^2+c*(q:ZMod M)^3) := by
    have h : w^2=q*(p^3+a*p^2*q+b*p*q^2+c*q^3) := by nlinarith [hw]
    have hh := congrArg (fun z : ℤ => (z : ZMod M)) h
    push_cast at hh
    exact hh
  refine ⟨(p:ZMod M)*(q:ZMod M)⁻¹,(w:ZMod M)*(q:ZMod M)⁻¹^2,?_⟩
  have h := normalize (a:ZMod M) b c p q w (q:ZMod M)⁻¹
    (ZMod.mul_inv_of_unit _ hu) hw'
  refine ⟨h.1,?_,?_⟩
  · have he : ((F a b c p q : ℤ) : ZMod M) =
        (p:ZMod M)^4-2*b*(p:ZMod M)^2*(q:ZMod M)^2-
        8*c*(p:ZMod M)*(q:ZMod M)^3+((b:ZMod M)^2-4*a*c)*(q:ZMod M)^4 := by
      simp only [F,homogeneousQuartic]
      push_cast
      ring
    rw [he]
    exact h.2.1
  · have he : ((G a b c p q : ℤ) : ZMod M) =
        4*((p:ZMod M)^3*q+a*(p:ZMod M)^2*(q:ZMod M)^2+
        b*(p:ZMod M)*(q:ZMod M)^3+c*(q:ZMod M)^4) := by
      simp only [G,homogeneousQuartic]
      push_cast
      ring
    rw [he]
    exact h.2.2

/-- A complete finite residue-ring exclusion applies to every primitive square pair. -/
theorem exclude_small (a b c p q : ℤ) (M : ℕ) (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+a*p^2*q+b*p*q^2+c*q^3)))
    (hex : ∀ x y : ZMod M, y^2=LocalSmall.f (a:ZMod M) b c x →
      ¬(LocalSmall.Funit (a:ZMod M) b c x=0 ∧ LocalSmall.Gunit (a:ZMod M) b c x=0))
    (hF : (M:ℤ) ∣ F a b c p q) (hG : (M:ℤ) ∣ G a b c p q) : False := by
  obtain ⟨x,y,hy,hx,hg⟩ := local_point a b c p q M (denominator_unit a b c p q M hc hF) hs
  apply hex x y hy
  have hf0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (F a b c p q) M).mpr hF
  have hg0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (G a b c p q) M).mpr hG
  rw [hf0,mul_zero] at hx
  rw [hg0,mul_zero] at hg
  exact ⟨hx.symm,hg.symm⟩

end LcmSix.LocalNormalization
