import TwoSidedPatterns
import MixedActual

namespace MixedStrips.TwoSided
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationBounds.ChainReturns
open _root_.ChainReturns

theorem returnOne_ge_four (m : ℕ) (hm : 3 ≤ m) : 4 ≤ returnOne m := by
  have le_lcm {a b : ℕ} (ha : 0<a) (hb : 4≤b) : 4 ≤ Nat.lcm a b :=
    le_trans hb (Nat.le_of_dvd (Nat.lcm_pos ha (by omega)) (Nat.dvd_lcm_right a b))
  by_cases h : m=3
  · subst m
    decide
  · unfold returnOne
    split <;> first | omega | (apply le_lcm <;> omega)

theorem actual_two_sided_exclusions (m : ℕ) (hm : 3 ≤ m)
    {k : ℕ} (heq : k=3*m+2) {hk : 7 ≤ k} {p : OverlapPath k}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m-1) (patternAA (onePeriod m-1) (m-1) (returnOne m))
        seg.deficitString ∧
    ¬ CellFactor (3*m-1) (patternBA (onePeriod m-1) (m-1) (returnOne m))
        seg.deficitString := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
  have hk' : k=v+8 := by omega
  subst hk'
  have hS : v+7=3*m+1 := by omega
  have hb0 : 3*3 ≤ m*(2*m+1) := Nat.mul_le_mul hm (by omega)
  have hb : 3 ≤ onePeriod m-1 := by unfold onePeriod; omega
  have hc : 2 ≤ m-1 := by omega
  have hr := returnOne_ge_two m hm
  have hn : 7 ≤ 3*m+1 := by omega
  have hpG : (cellG (3*m+1) hn)^(onePeriod m-1) = (cellG (3*m+1) hn)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    have hpos : 1 ≤ onePeriod m := by unfold onePeriod; nlinarith
    rw [← pow_succ,Nat.sub_add_cancel hpos,onePeriod]
    exact cellG_return_residue1 m hn
  have hret := efficientOne_completed_pair_return m hm hn
  have transport (s : ℕ) (he : s = 3*m+1) (hs : 7 ≤ s) :
      (cellG s hs)^(onePeriod m-1) = (cellG s hs)⁻¹ ∧
      (cellRho s hs * (cellG s hs)^(m-1) * cellRho s hs *
        (cellG s hs)^(onePeriod m-1))^returnOne m = 1 := by
    subst s
    exact ⟨hpG, hret⟩
  have ⟨hpred,horder⟩ := transport (v+7) hS (by omega)
  rw [show 3*m-1=v+5 by omega]
  exact ⟨actual_AA v _ _ _ hb (by omega) (by omega) horder seg,
    actual_BA v _ _ _ (by omega) hb hc (by omega) hpred horder seg⟩
end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.actual_two_sided_exclusions
