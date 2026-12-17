import FlankExamples
import TwoSidedEntry

namespace Flank
open SuperpermutationLowerBound.ChainReturns

/-- Keep the other residue classes and small-size baseline unchanged. -/
noncomputable def allSizes (n : ℕ) : ℕ :=
  if 19 ≤ n ∧ n%3=1 then lower (n/3)
  else if 13 ≤ n then GeneralThree.secondBound n
  else GeneralAlt.publishedBaseline n

theorem all_words (n : ℕ) (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    allSizes n ≤ w.length := by
  unfold allSizes
  split
  next h =>
    obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 6 ≤ m ∧ n=3*m+1 := ⟨n/3, by omega, by omega⟩
    rw [show (3*m+1)/3=m by omega]
    exact word_lower m hm w hw
  next =>
    split
    next h => exact GeneralThree.checked_second_lower n h w hw
    next =>
      apply GeneralAlt.publishedBaseline_valid n w
      intro p hl hp
      obtain ⟨u,v,h⟩ := hw p hp hl
      exact ⟨u,v,h.symm⟩

/-- The exact comparison is with the inherited December 12 three-branch expression. -/
theorem versus65 (m : ℕ) (hm : 6 ≤ m) :
    (GeneralThree.secondBound (3*m+1):ℚ) +
       ((3*m).factorial:ℚ)/((GeneralAlt.publicReturn m:ℚ)^2*((3*m:ℕ):ℚ)^6)
       ≤ (allSizes (3*m+1):ℚ) := by
  have h4 : 4 ≤ m := by omega
  have hr : PaidMotif.radius m = GeneralAlt.publicReturn m := by
    unfold PaidMotif.radius; split_ifs <;> omega
  have hmod : (3*m+1)%3=1 := by omega
  have hsel : 19 ≤ 3*m+1 := by omega
  have hdiv : (3*m+1)/3=m := by omega
  have ho : GeneralThree.secondBound (3*m+1) = PaidMotif.paidBound m h4 := by
    simp [GeneralThree.secondBound, GeneralThree.piecewiseBound,hmod,hdiv,h4]
  rw [ho,allSizes,ite_eq_left ⟨hsel,hmod⟩,hdiv]
  unfold PaidMotif.paidBound
  rw [hr]
  exact scaled_improvement m _ hm (PaidMotif.repeatCap_ge m h4)

theorem strict65 (m : ℕ) (hm : 6 ≤ m) :
    GeneralThree.secondBound (3*m+1) < allSizes (3*m+1) := by
  have hs : 0 < 3*m := by omega
  have hr : 0 < GeneralAlt.publicReturn m := by have := order_ge m hm; omega
  have hh := versus65 m hm
  have hf : (0:ℚ) < (3*m).factorial := by exact_mod_cast Nat.factorial_pos _
  have hlt : (GeneralThree.secondBound (3*m+1):ℚ) < (allSizes (3*m+1):ℚ) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hh
  exact_mod_cast hlt
end Flank

#print axioms Flank.all_words
#print axioms Flank.versus65
#print axioms Flank.strict65
