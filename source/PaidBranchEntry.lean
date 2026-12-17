import PaidBranchFinish
import PaidMotifFinite
import CollisionExamples

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def radius (m : ℕ) : ℕ :=
  if m=4 then 3 else if m=5 then 7 else GeneralAlt.publicReturn m

theorem publicRadius_ge (m : ℕ) (hm : 4≤m) : 3≤GeneralAlt.publicReturn m := by
  let n := 3*m
  change 3≤SuperpermutationBounds.ChainReturns.returnZero n
  have hn : 12≤n := by dsimp [n]; omega
  unfold SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h7
  · omega
  · obtain ⟨hu,hun,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec (by omega : 2≤n) h7
    let u := SuperpermutationBounds.ChainReturns.inverseSeven n
    change 3≤u*(n-u)
    by_cases h : 3≤u
    · have H := Nat.mul_le_mul h (show 1≤n-u by dsimp [u]; omega)
      simpa using H
    · have H := Nat.mul_le_mul (show 1≤u by exact hu) (show 3≤n-u by dsimp [u] at *; omega)
      simpa using H

theorem radius_ge (m : ℕ) (hm : 4≤m) : 3≤radius m := by
  unfold radius
  split_ifs <;> first | decide | exact publicRadius_ge m hm

theorem radius_both (m : ℕ) (hm : 4≤m) : GeneralAlt.Both m (radius m) := by
  unfold radius
  split_ifs with h4 h5
  · subst m
    exact GeneralAlt.CollisionFormula.both_of_hits 4 3 (by decide)
      GeneralAlt.CollisionFormula.hits13
  · subst m
    exact GeneralAlt.CollisionFormula.both_of_hits 5 7 (by decide)
      GeneralAlt.CollisionFormula.hits16
  · exact GeneralAlt.public_both m (by omega)

noncomputable def repeatCap (m : ℕ) (hm : 4≤m) : ℕ :=
  if m=4 then 2 else if m=5 then 7 else if m=6 ∨ m=7 ∨ m=8 then 2
  else cap (3*m) (2*m-1) (radius m) (by omega)

theorem repeatCap_ge (m : ℕ) (hm : 4≤m) : 2≤repeatCap m hm := by
  unfold repeatCap
  split_ifs <;> first | decide | exact cap_ge _ _ _ _

theorem repeatCap_actual (m : ℕ) (hm : 4≤m) :
    HasPaidCap m (radius m) (repeatCap m hm) := by
  intro hk p hp seg
  by_cases h4 : m = 4
  · subst m
    exact actualPaid13 seg
  by_cases h5 : m = 5
  · subst m
    exact actualPaid16 seg
  by_cases h6 : m = 6
  · subst m
    exact actualPaid19 seg
  by_cases h7 : m = 7
  · subst m
    exact actualPaid22 seg
  by_cases h8 : m = 8
  · subst m
    exact actualPaid25 seg
  have hs : ¬(m=6 ∨ m=7 ∨ m=8) := by simp [h6,h7,h8]
  simpa only [repeatCap,h4,h5,hs,ite_false] using
    actual_motif_cap (3*m) (2*m-1) (radius m) (by omega) seg

noncomputable def paidBound (m : ℕ) (hm : 4≤m) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
    (priceP (2*m-1) (radius m) (repeatCap m hm))
    (priceT (2*m-1) (radius m) (repeatCap m hm))

def PaidLowerBound : Prop :=
  ∀ m : ℕ, ∀ hm : 4≤m, ∀ w : Almanac.Word (3*m+1),
    Almanac.IsSuperpermutation (3*m+1) w → paidBound m hm ≤ w.length

theorem checked_paid_lower : PaidLowerBound := by
  intro m hm w hw
  exact actual_paid_word m (radius m) (repeatCap m hm) hm (radius_ge m hm)
    (repeatCap_ge m hm) (radius_both m hm) (repeatCap_actual m hm) w hw

end PaidMotif
#print axioms PaidMotif.checked_paid_lower
