/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import LcmSix.HeightCertificates
import Lean.Elab.Tactic.Omega

/-!
# Finite coordinate boxes for the minimum-height argument

In each of the four bounded boxes, kernel computation verifies the required
size gap after two gcd-normalized quartic steps on every coordinate pair.
No coprimality or cubic-square filter is needed, and there is no assumption
that an external list of rational points is complete.
The connection to actual points and the height bound is separate.
-/

namespace LcmSix.MinimumBox

/-- The quartic step with the positive gcd removed on primitive inputs. -/
def step (a b c : ℤ) (T : ℤ × ℤ) : ℤ × ℤ :=
  let F := HeightCertificates.F a b c T.1 T.2
  let G := HeightCertificates.G a b c T.1 T.2
  let d := Int.gcd F G
  (F/(d:ℤ), G/(d:ℤ))

/-- Integer projective size after two such steps from the pair (X,Z²). -/
def size2 (a b c X : ℤ) (Z : ℕ) : ℤ :=
  let T := step a b c (step a b c (X,(Z:ℤ)^2))
  max |T.1| |T.2|

/-- The finite predicate includes both ends of the symmetric X interval
and precisely the positive Z from 1 through K. -/
def Checked (a b c D : ℤ) (B K : ℕ) : Prop :=
  ∀ u : Fin (2*B+1), ∀ v : Fin K,
    let X := (u.val:ℤ) - B
    let Z := v.val + 1
    1024*D < (size2 a b c X Z)^3

/-- Transfer a complete finite check to arbitrary integer coordinates. -/
theorem gap_of_checked {a b c D : ℤ} {B K : ℕ} (h : Checked a b c D B K)
    (X : ℤ) (Z : ℕ) (hx : -(B:ℤ) ≤ X) (hx' : X ≤ B)
    (hz : 0 < Z) (hz' : Z ≤ K) :
    1024*D < (size2 a b c X Z)^3 := by
  let u : Fin (2*B+1) := ⟨(X+B).toNat, by omega⟩
  let v : Fin K := ⟨Z-1, by omega⟩
  have hu : (u.val:ℤ) - B = X := by dsimp [u]; omega
  have hv : v.val + 1 = Z := by dsimp [v]; omega
  have hg := h u v
  dsimp only at hg
  rw [hu,hv] at hg
  exact hg

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Direct finite verification of all 156 coordinate pairs for branch (1,2). -/
theorem checked1_2 : Checked (-1) (-65) 261 4608 19 4 := by
  unfold Checked
  decide

/-- Every coordinate pair in this box gives the strict two-step gap. -/
theorem branch1_2 (X : ℤ) (Z : ℕ) (hx : -(19:ℤ) ≤ X) (hx' : X ≤ 19)
    (hz : 0 < Z) (hz' : Z ≤ 4) :
    1024*4608 < (size2 (-1) (-65) 261 X Z)^3 :=
  gap_of_checked checked1_2 X Z hx hx' hz hz'

/-- Direct finite verification of all 1557 coordinate pairs for branch (1,5). -/
theorem checked1_5 : Checked (-1) (-408) 6912 460800 86 9 := by
  unfold Checked
  decide

/-- Every coordinate pair in this box gives the strict two-step gap. -/
theorem branch1_5 (X : ℤ) (Z : ℕ) (hx : -(86:ℤ) ≤ X) (hx' : X ≤ 86)
    (hz : 0 < Z) (hz' : Z ≤ 9) :
    1024*460800 < (size2 (-1) (-408) 6912 X Z)^3 :=
  gap_of_checked checked1_5 X Z hx hx' hz hz'

/-- Direct finite verification of all 7035 coordinate pairs for branch (1,10). -/
theorem checked1_10 : Checked 1 (-1633) 97763 9331200 234 15 := by
  unfold Checked
  decide

/-- Every coordinate pair in this box gives the strict two-step gap. -/
theorem branch1_10 (X : ℤ) (Z : ℕ) (hx : -(234:ℤ) ≤ X) (hx' : X ≤ 234)
    (hz : 0 < Z) (hz' : Z ≤ 15) :
    1024*9331200 < (size2 1 (-1633) 97763 X Z)^3 :=
  gap_of_checked checked1_10 X Z hx hx' hz hz'

/-- Direct finite verification of all 2270 coordinate pairs for branch (2,5). -/
theorem checked2_5 : Checked 1 (-1633) 32963 1036800 113 10 := by
  unfold Checked
  decide

/-- Every coordinate pair in this box gives the strict two-step gap. -/
theorem branch2_5 (X : ℤ) (Z : ℕ) (hx : -(113:ℤ) ≤ X) (hx' : X ≤ 113)
    (hz : 0 < Z) (hz' : Z ≤ 10) :
    1024*1036800 < (size2 1 (-1633) 32963 X Z)^3 :=
  gap_of_checked checked2_5 X Z hx hx' hz hz'

end LcmSix.MinimumBox
