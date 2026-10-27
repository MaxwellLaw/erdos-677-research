/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Mathlib.Data.ZMod.Basic

/-!
# Kernel certificates for the eleven small-prime local exclusions

The square masks are untrusted witnesses exported by
`scripts/export_local_small.py`. Every square residue is covered, and every
covered cubic residue excludes simultaneous vanishing of Funit and Gunit.
Both finite checks use ordinary `decide`; the generic bridge removes the
mask and gives a theorem for all actual x,y in each residue ring. No field
cancellation is used for these composite prime-power moduli.
-/

namespace LcmSix.LocalSmall

/-- The affine integral cubic, interpreted in any commutative ring. -/
def f {R : Type*} [CommRing R] (a b c x : R) : R := x^3+a*x^2+b*x+c

/-- Quartic duplication numerator in the unit-denominator chart. -/
def Funit {R : Type*} [CommRing R] (a b c x : R) : R :=
  x^4-2*b*x^2-8*c*x+(b^2-4*a*c)

/-- Quartic duplication denominator in the unit-denominator chart. -/
def Gunit {R : Type*} [CommRing R] (a b c x : R) : R := 4*f a b c x

/-- A bitmask need only cover all squares; no converse is required. -/
def squareTable {M : ℕ} (mask : ℕ) (x : ZMod M) : Bool := mask.testBit x.val

/-- Two linear-size finite checks imply the full two-variable exclusion. -/
theorem exclude_of_square_table {M : ℕ} (a b c : ZMod M) (mask : ℕ)
    (cover : ∀ y : ZMod M, squareTable mask (y^2)=true)
    (exclude : ∀ x : ZMod M, squareTable mask (f a b c x)=true →
      ¬(Funit a b c x=0 ∧ Gunit a b c x=0))
    (x y : ZMod M) (hcurve : y^2=f a b c x) :
    ¬(Funit a b c x=0 ∧ Gunit a b c x=0) := by
  apply exclude x
  rw [← hcurve]
  exact cover y

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def squareMask27 : ℕ := 38348435

/-- Kernel-checked forward coverage of all square residues modulo 27. -/
theorem squares_mod27 : ∀ y : ZMod 27, squareTable squareMask27 (y^2)=true := by
  decide

def squareMask32 : ℕ := 33751571

/-- Kernel-checked forward coverage of all square residues modulo 32. -/
theorem squares_mod32 : ∀ y : ZMod 32, squareTable squareMask32 (y^2)=true := by
  decide

def squareMask125 : ℕ := 24697914995783230640893687520010259027

/-- Kernel-checked forward coverage of all square residues modulo 125. -/
theorem squares_mod125 : ∀ y : ZMod 125, squareTable squareMask125 (y^2)=true := by
  decide

def squareMask128 : ℕ := 2668882576834431627811302641479385619

/-- Kernel-checked forward coverage of all square residues modulo 128. -/
theorem squares_mod128 : ∀ y : ZMod 128, squareTable squareMask128 (y^2)=true := by
  decide

def squareMask243 : ℕ := 4038561496530043074841184381529856286216989599619015729186369026809996947

/-- Kernel-checked forward coverage of all square residues modulo 243. -/
theorem squares_mod243 : ∀ y : ZMod 243, squareTable squareMask243 (y^2)=true := by
  decide

def squareMask2187 : ℕ := 6434847680979005898495626046786211583133744430850860111376831287348001966185889989715630390227015958475507502999670258366046904758122337414906055131568465490165369069842175406304165254630282230766315781449384446354122919520721218732139351021922594842406117683818613703695920037823445380827357548365058119493976351268289907657668021466620333658790347817092308055974373682077813390254876675362454954820048633326771472379487480206138593485115149316221207289684695880905890720785928473579670550903752624546634599855837619957967705553989220085761495741707654978488405773490406171616864841178023897680767613971516724722880175909158034263160003233700429245836764819

/-- Kernel-checked forward coverage of all square residues modulo 2187. -/
theorem squares_mod2187 : ∀ y : ZMod 2187, squareTable squareMask2187 (y^2)=true := by
  decide

namespace Branch1_2

/-- Kernel-checked exclusion for each covered cubic residue modulo 32. -/
theorem table_mod32 : ∀ x : ZMod 32,
    squareTable squareMask32 (f (-1) (-65) (261) x)=true →
      ¬(Funit (-1) (-65) (261) x=0 ∧ Gunit (-1) (-65) (261) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod32 (x y : ZMod 32) (hcurve : y^2=f (-1) (-65) (261) x) :
    ¬(Funit (-1) (-65) (261) x=0 ∧ Gunit (-1) (-65) (261) x=0) :=
  exclude_of_square_table (-1) (-65) (261) squareMask32 squares_mod32 table_mod32 x y hcurve

end Branch1_2

namespace Branch1_2

/-- Kernel-checked exclusion for each covered cubic residue modulo 27. -/
theorem table_mod27 : ∀ x : ZMod 27,
    squareTable squareMask27 (f (-1) (-65) (261) x)=true →
      ¬(Funit (-1) (-65) (261) x=0 ∧ Gunit (-1) (-65) (261) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod27 (x y : ZMod 27) (hcurve : y^2=f (-1) (-65) (261) x) :
    ¬(Funit (-1) (-65) (261) x=0 ∧ Gunit (-1) (-65) (261) x=0) :=
  exclude_of_square_table (-1) (-65) (261) squareMask27 squares_mod27 table_mod27 x y hcurve

end Branch1_2

namespace Branch1_5

/-- Kernel-checked exclusion for each covered cubic residue modulo 128. -/
theorem table_mod128 : ∀ x : ZMod 128,
    squareTable squareMask128 (f (-1) (-408) (6912) x)=true →
      ¬(Funit (-1) (-408) (6912) x=0 ∧ Gunit (-1) (-408) (6912) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod128 (x y : ZMod 128) (hcurve : y^2=f (-1) (-408) (6912) x) :
    ¬(Funit (-1) (-408) (6912) x=0 ∧ Gunit (-1) (-408) (6912) x=0) :=
  exclude_of_square_table (-1) (-408) (6912) squareMask128 squares_mod128 table_mod128 x y hcurve

end Branch1_5

namespace Branch1_5

/-- Kernel-checked exclusion for each covered cubic residue modulo 27. -/
theorem table_mod27 : ∀ x : ZMod 27,
    squareTable squareMask27 (f (-1) (-408) (6912) x)=true →
      ¬(Funit (-1) (-408) (6912) x=0 ∧ Gunit (-1) (-408) (6912) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod27 (x y : ZMod 27) (hcurve : y^2=f (-1) (-408) (6912) x) :
    ¬(Funit (-1) (-408) (6912) x=0 ∧ Gunit (-1) (-408) (6912) x=0) :=
  exclude_of_square_table (-1) (-408) (6912) squareMask27 squares_mod27 table_mod27 x y hcurve

end Branch1_5

namespace Branch1_5

/-- Kernel-checked exclusion for each covered cubic residue modulo 125. -/
theorem table_mod125 : ∀ x : ZMod 125,
    squareTable squareMask125 (f (-1) (-408) (6912) x)=true →
      ¬(Funit (-1) (-408) (6912) x=0 ∧ Gunit (-1) (-408) (6912) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod125 (x y : ZMod 125) (hcurve : y^2=f (-1) (-408) (6912) x) :
    ¬(Funit (-1) (-408) (6912) x=0 ∧ Gunit (-1) (-408) (6912) x=0) :=
  exclude_of_square_table (-1) (-408) (6912) squareMask125 squares_mod125 table_mod125 x y hcurve

end Branch1_5

namespace Branch1_10

/-- Kernel-checked exclusion for each covered cubic residue modulo 32. -/
theorem table_mod32 : ∀ x : ZMod 32,
    squareTable squareMask32 (f (1) (-1633) (97763) x)=true →
      ¬(Funit (1) (-1633) (97763) x=0 ∧ Gunit (1) (-1633) (97763) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod32 (x y : ZMod 32) (hcurve : y^2=f (1) (-1633) (97763) x) :
    ¬(Funit (1) (-1633) (97763) x=0 ∧ Gunit (1) (-1633) (97763) x=0) :=
  exclude_of_square_table (1) (-1633) (97763) squareMask32 squares_mod32 table_mod32 x y hcurve

end Branch1_10

namespace Branch1_10

/-- Kernel-checked exclusion for each covered cubic residue modulo 2187. -/
theorem table_mod2187 : ∀ x : ZMod 2187,
    squareTable squareMask2187 (f (1) (-1633) (97763) x)=true →
      ¬(Funit (1) (-1633) (97763) x=0 ∧ Gunit (1) (-1633) (97763) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod2187 (x y : ZMod 2187) (hcurve : y^2=f (1) (-1633) (97763) x) :
    ¬(Funit (1) (-1633) (97763) x=0 ∧ Gunit (1) (-1633) (97763) x=0) :=
  exclude_of_square_table (1) (-1633) (97763) squareMask2187 squares_mod2187 table_mod2187 x y hcurve

end Branch1_10

namespace Branch1_10

/-- Kernel-checked exclusion for each covered cubic residue modulo 125. -/
theorem table_mod125 : ∀ x : ZMod 125,
    squareTable squareMask125 (f (1) (-1633) (97763) x)=true →
      ¬(Funit (1) (-1633) (97763) x=0 ∧ Gunit (1) (-1633) (97763) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod125 (x y : ZMod 125) (hcurve : y^2=f (1) (-1633) (97763) x) :
    ¬(Funit (1) (-1633) (97763) x=0 ∧ Gunit (1) (-1633) (97763) x=0) :=
  exclude_of_square_table (1) (-1633) (97763) squareMask125 squares_mod125 table_mod125 x y hcurve

end Branch1_10

namespace Branch2_5

/-- Kernel-checked exclusion for each covered cubic residue modulo 32. -/
theorem table_mod32 : ∀ x : ZMod 32,
    squareTable squareMask32 (f (1) (-1633) (32963) x)=true →
      ¬(Funit (1) (-1633) (32963) x=0 ∧ Gunit (1) (-1633) (32963) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod32 (x y : ZMod 32) (hcurve : y^2=f (1) (-1633) (32963) x) :
    ¬(Funit (1) (-1633) (32963) x=0 ∧ Gunit (1) (-1633) (32963) x=0) :=
  exclude_of_square_table (1) (-1633) (32963) squareMask32 squares_mod32 table_mod32 x y hcurve

end Branch2_5

namespace Branch2_5

/-- Kernel-checked exclusion for each covered cubic residue modulo 243. -/
theorem table_mod243 : ∀ x : ZMod 243,
    squareTable squareMask243 (f (1) (-1633) (32963) x)=true →
      ¬(Funit (1) (-1633) (32963) x=0 ∧ Gunit (1) (-1633) (32963) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod243 (x y : ZMod 243) (hcurve : y^2=f (1) (-1633) (32963) x) :
    ¬(Funit (1) (-1633) (32963) x=0 ∧ Gunit (1) (-1633) (32963) x=0) :=
  exclude_of_square_table (1) (-1633) (32963) squareMask243 squares_mod243 table_mod243 x y hcurve

end Branch2_5

namespace Branch2_5

/-- Kernel-checked exclusion for each covered cubic residue modulo 125. -/
theorem table_mod125 : ∀ x : ZMod 125,
    squareTable squareMask125 (f (1) (-1633) (32963) x)=true →
      ¬(Funit (1) (-1633) (32963) x=0 ∧ Gunit (1) (-1633) (32963) x=0) := by
  decide

/-- Unconditional local-square exclusion on the entire residue ring. -/
theorem mod125 (x y : ZMod 125) (hcurve : y^2=f (1) (-1633) (32963) x) :
    ¬(Funit (1) (-1633) (32963) x=0 ∧ Gunit (1) (-1633) (32963) x=0) :=
  exclude_of_square_table (1) (-1633) (32963) squareMask125 squares_mod125 table_mod125 x y hcurve

end Branch2_5

end LcmSix.LocalSmall
