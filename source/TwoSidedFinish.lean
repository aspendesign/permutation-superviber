import TwoSidedTransfer
import AlmanacDefs

namespace MixedStrips.TwoSided
open _root_.ChainReturns
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationBounds.ChainReturns

theorem actual_packing (m : ℕ) (hm : 3 ≤ m) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2) (by omega)
      (priceP m (returnOne m)) (priceT m (returnOne m)) := by
  intro p hp seg
  have hn : 7 ≤ 3*m+1 := by omega
  have hret := actual_segment_returnAvoidance hn seg
  have hmod : (3*m+1) % 3 = 1 := by omega
  have hdiv : (3*m+1) / 3 = m := by omega
  have hbasic : BasicCellAvoidance (3*m+1-2) (onePeriod m) seg.deficitString :=
    by simpa only [period_onePeriod] using hret.basic
  have hlocal : ResidueOneAvoidance (3*m+1-2) m seg.deficitString :=
    by simpa only [hdiv] using hret.residueOne hmod
  have hR := returnOne_ge_four m hm
  have hpE : ¬ CellFactor (3*m+1-2)
      (repeatedCells (eff (onePeriod m-1) (m-1)) (returnOne m)) seg.deficitString := by
    unfold eff
    apply actual_periodic_pair_avoidance (3*m+1) hn p hp seg
    · have hb : 2 ≤ onePeriod m := by unfold onePeriod; nlinarith
      omega
    · omega
    · omega
    · exact SuperpermutationLowerBound.Refinement.ChainReturns.efficientOne_completed_pair_return m hm hn
  have ⟨hpB,_⟩ := MixedStrips.actual_mixed_exclusions m hm (by omega) seg
  have ⟨ha,hb⟩ := actual_two_sided_exclusions m hm (by omega) seg
  have hpB' : ¬ CellFactor (3*m+1-2)
      (patternRight (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using hpB
  have hAA : ¬ CellFactor (3*m+1-2)
      (patternAA (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using ha
  have hBA : ¬ CellFactor (3*m+1-2)
      (patternBA (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using hb
  change ChainPacking (3*m+1-2) (priceP m (returnOne m))
    (priceT m (returnOne m)) seg.deficitString
  intro gaps hg before after hd
  let ls := chainLengths (3*m+1-2) gaps
  have hreal : RealizesChains (3*m+1-2) ls seg.deficitString :=
    realizes_chainLengths (by omega) hg hd
  have hpos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive _ gaps
  have hne : ls ≠ [] := chainLengthsFrom_nonempty _ 1 gaps
  have hsum : 2*(ls.sum : ℚ) ≤ 2*priceP m (returnOne m) +
      priceT m (returnOne m)*((ls.length : ℚ)-1) := by
    by_cases hlen : 2 ≤ ls.length
    · have hper : 1 ≤ onePeriod m := by unfold onePeriod; nlinarith
      exact chain_sum_two_sided hm hR hreal (chain_bound_of_basic hper hreal hpos hbasic hlen)
        (oneSuccessors_of_avoidance hreal hpos hlocal) hne hpE hpB' hAA hBA
    · have hlen1 : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x:ℚ) ≤ onePeriod m := by exact_mod_cast hb
      have posD : 0 < denominator (returnOne m) := by
        have hh : (4:ℚ) ≤ returnOne m := by exact_mod_cast hR
        unfold denominator
        linarith
      have hcorr : 0 ≤ 3/(2*denominator (returnOne m)) := by positivity
      simp only [hx,List.sum_singleton,List.length_singleton,Nat.cast_one,sub_self,mul_zero,add_zero]
      unfold priceP
      linarith
  dsimp [ls] at hsum
  rw [chainLengths_sum,chainLengths_length] at hsum
  push_cast at hsum
  simpa only [show 3*m+1-2-2=3*m-3 by omega,show 3*m-1-2=3*m-3 by omega,add_sub_cancel_right] using hsum

noncomputable def mixedBound (m : ℕ) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2)
    (priceP m (returnOne m)) (priceT m (returnOne m))

theorem word_lower_two_sided (m : ℕ) (hm : 3 ≤ m)
    (w : Almanac.Word (3*m+2)) (hw : Almanac.IsSuperpermutation (3*m+2) w) :
    mixedBound m ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [show 3*m+2-1=3*m+1 by omega] using strong_admissible m (returnOne m) hm (returnOne_ge_four m hm)
  · exact actual_packing m hm
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.word_lower_two_sided
