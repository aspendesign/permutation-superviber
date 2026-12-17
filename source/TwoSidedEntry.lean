import GeneralThree
import TwoSidedFinish

namespace GeneralThree

noncomputable def secondBound (n : ℕ) : ℕ :=
  if n%3=2 then MixedStrips.TwoSided.mixedBound (n/3) else piecewiseBound n

def SecondGeneralLower : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ w : Almanac.Word n,
    Almanac.IsSuperpermutation n w → secondBound n ≤ w.length

theorem checked_second_lower : SecondGeneralLower := by
  intro n hn w hw
  by_cases h : n%3=2
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 3 ≤ m ∧ n=3*m+2 :=
      ⟨n/3, by omega, by omega⟩
    have hdiv : (3*m+2)/3=m := by omega
    simpa only [secondBound,h,ite_true,hdiv] using
      MixedStrips.TwoSided.word_lower_two_sided m hm w hw
  · simpa only [secondBound,h,ite_false] using checked_lower n hn w hw

end GeneralThree
#print axioms GeneralThree.checked_second_lower
