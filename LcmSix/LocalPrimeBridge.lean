/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.LocalNormalization

/-!
# Applying the large-prime exclusions to primitive square-coordinate pairs

A denominator coprime to ell is a unit modulo ell^2. The already proved local
normalization is lifted to integers; all congruence transfers use divisibility.
No field structure on a composite residue ring is assumed.
-/
namespace LcmSix.LocalPrimeBridge

private theorem f_cast {R : Type*} [CommRing R] (a b c x : ℤ) :
    ((LocalPrime.f a b c x : ℤ) : R)=LocalSmall.f (a:R) b c x := by
  simp [LocalPrime.f,LocalSmall.f]

private theorem F_cast {R : Type*} [CommRing R] (a b c x : ℤ) :
    ((LocalPrime.F a b c x : ℤ) : R)=LocalSmall.Funit (a:R) b c x := by
  unfold LocalPrime.F LocalSmall.Funit
  push_cast
  ring

private theorem G_cast {R : Type*} [CommRing R] (a b c x : ℤ) :
    ((LocalPrime.G a b c x : ℤ) : R)=LocalSmall.Gunit (a:R) b c x := by
  simp [LocalPrime.G,LocalPrime.f,LocalSmall.Gunit,LocalSmall.f]

/-- An integer local-square exclusion applies to every primitive square pair.
The modulus ell need only be nonzero: any primality requirements are proved
inside the supplied local exclusion, not silently inferred here. -/
theorem exclude_large (a b c p q : ℤ) (ell : ℕ) (hell : ell≠0)
    (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+a*p^2*q+b*p*q^2+c*q^3)))
    (hex : ∀ x y : ℤ, (ell:ℤ)^2 ∣ y^2-LocalPrime.f a b c x →
      (ell:ℤ) ∣ LocalPrime.F a b c x → (ell:ℤ) ∣ LocalPrime.G a b c x → False)
    (hF : (ell:ℤ) ∣ HeightCertificates.F a b c p q)
    (hG : (ell:ℤ) ∣ HeightCertificates.G a b c p q) : False := by
  have : NeZero (ell^2) := ⟨pow_ne_zero _ hell⟩
  have hcop : IsCoprime (ell:ℤ) q :=
    (LocalNormalization.F_coprime_q a b c p q hc).of_isCoprime_of_dvd_left hF
  have hcop2 : IsCoprime ((ell^2:ℕ):ℤ) q := by
    simpa only [Nat.cast_pow] using hcop.pow_left (m:=2)
  have hu : IsUnit (q : ZMod (ell^2)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime q (ell^2)).mpr hcop2
  obtain ⟨x,y,hy,hx,hg⟩ := LocalNormalization.local_point a b c p q (ell^2) hu hs
  let xi : ℤ := x.val
  let yi : ℤ := y.val
  let ti : ℤ := ((q : ZMod (ell^2))⁻¹).val
  have hxi : (xi : ZMod (ell^2))=x := by simp [xi]
  have hyi : (yi : ZMod (ell^2))=y := by simp [yi]
  have hti : (ti : ZMod (ell^2))=(q : ZMod (ell^2))⁻¹ := by simp [ti]
  have hsq : ((ell^2:ℕ):ℤ) ∣ yi^2-LocalPrime.f a b c xi := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ell^2)).mp
    push_cast
    rw [f_cast,hxi,hyi]
    exact sub_eq_zero.mpr hy
  have hfc : ((ell^2:ℕ):ℤ) ∣ ti^4*HeightCertificates.F a b c p q-LocalPrime.F a b c xi := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ell^2)).mp
    push_cast
    rw [F_cast,hxi,hti]
    exact sub_eq_zero.mpr hx
  have hgc : ((ell^2:ℕ):ℤ) ∣ ti^4*HeightCertificates.G a b c p q-LocalPrime.G a b c xi := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ell^2)).mp
    push_cast
    rw [G_cast,hxi,hti]
    exact sub_eq_zero.mpr hg
  have hd : (ell:ℤ) ∣ ((ell^2:ℕ):ℤ) := by
    simpa only [Nat.cast_pow] using dvd_pow_self (ell:ℤ) (by decide : 2≠0)
  apply hex xi yi (by simpa only [Nat.cast_pow] using hsq)
  · have h := dvd_sub (dvd_mul_of_dvd_right hF (ti^4)) (hd.trans hfc)
    simpa only [sub_sub_cancel] using h
  · have h := dvd_sub (dvd_mul_of_dvd_right hG (ti^4)) (hd.trans hgc)
    simpa only [sub_sub_cancel] using h

/-- Primitive square-coordinate exclusion for the first model at 29. -/
theorem branch1_2_29 (p q : ℤ) (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+(-1)*p^2*q+(-65)*p*q^2+261*q^3)))
    (hF : (29:ℤ) ∣ HeightCertificates.F (-1) (-65) 261 p q)
    (hG : (29:ℤ) ∣ HeightCertificates.G (-1) (-65) 261 p q) : False :=
  exclude_large (-1) (-65) 261 p q 29 (by decide) hc hs LocalPrime.branch1_2_29 hF hG

/-- Primitive square-coordinate exclusion for the first model at 103. -/
theorem branch1_2_103 (p q : ℤ) (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+(-1)*p^2*q+(-65)*p*q^2+261*q^3)))
    (hF : (103:ℤ) ∣ HeightCertificates.F (-1) (-65) 261 p q)
    (hG : (103:ℤ) ∣ HeightCertificates.G (-1) (-65) 261 p q) : False :=
  exclude_large (-1) (-65) 261 p q 103 (by decide) hc hs LocalPrime.branch1_2_103 hF hG

/-- Primitive square-coordinate exclusion for the second model at 2687. -/
theorem branch1_5_2687 (p q : ℤ) (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+(-1)*p^2*q+(-408)*p*q^2+6912*q^3)))
    (hF : (2687:ℤ) ∣ HeightCertificates.F (-1) (-408) 6912 p q)
    (hG : (2687:ℤ) ∣ HeightCertificates.G (-1) (-408) 6912 p q) : False :=
  exclude_large (-1) (-408) 6912 p q 2687 (by decide) hc hs LocalPrime.branch1_5_2687 hF hG

/-- Primitive square-coordinate exclusion for the third model at 33403. -/
theorem branch1_10_33403 (p q : ℤ) (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+1*p^2*q+(-1633)*p*q^2+97763*q^3)))
    (hF : (33403:ℤ) ∣ HeightCertificates.F 1 (-1633) 97763 p q)
    (hG : (33403:ℤ) ∣ HeightCertificates.G 1 (-1633) 97763 p q) : False :=
  exclude_large 1 (-1633) 97763 p q 33403 (by decide) hc hs LocalPrime.branch1_10_33403 hF hG

/-- Primitive square-coordinate exclusion for the fourth model at 15907. -/
theorem branch2_5_15907 (p q : ℤ) (hc : IsCoprime p q)
    (hs : IsSquare (q*(p^3+1*p^2*q+(-1633)*p*q^2+32963*q^3)))
    (hF : (15907:ℤ) ∣ HeightCertificates.F 1 (-1633) 32963 p q)
    (hG : (15907:ℤ) ∣ HeightCertificates.G 1 (-1633) 32963 p q) : False :=
  exclude_large 1 (-1633) 32963 p q 15907 (by decide) hc hs LocalPrime.branch2_5_15907 hF hG

end LcmSix.LocalPrimeBridge
