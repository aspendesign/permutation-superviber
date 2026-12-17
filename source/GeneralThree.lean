import DirectedPacking
import PaidBranchEntry
import MixedFinish

namespace GeneralThree

noncomputable def piecewiseBound (n : ℕ) : ℕ :=
  if n % 3 = 0 then DirectedPacking.branchBound n
  else if n % 3 = 1 then
    if hm : 4 ≤ n/3 then PaidMotif.paidBound (n/3) hm else 0
  else MixedStrips.mixedBound (n/3)

def ImprovedGeneralLower : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ w : Almanac.Word n,
    Almanac.IsSuperpermutation n w → piecewiseBound n ≤ w.length

theorem checked_lower : ImprovedGeneralLower := by
  intro n hn w hw
  by_cases h0 : n % 3 = 0
  · simpa only [piecewiseBound,h0,ite_true] using
      DirectedPacking.checked_directed n (by omega) h0 w hw
  by_cases h1 : n % 3 = 1
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ n = 3*m+1 :=
      ⟨n/3,by omega,by omega⟩
    have hdiv : (3*m+1)/3 = m := by omega
    simpa only [piecewiseBound,h0,h1,ite_false,ite_true,hdiv,dite_eq_left hm,Nat.one_ne_zero] using
      PaidMotif.checked_paid_lower m hm w hw
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 3 ≤ m ∧ n = 3*m+2 :=
      ⟨n/3,by omega,by omega⟩
    have hdiv : (3*m+2)/3 = m := by omega
    simpa only [piecewiseBound,h0,h1,ite_false,hdiv] using
      MixedStrips.word_lower_mixed m hm w hw

end GeneralThree
#print axioms GeneralThree.checked_lower
