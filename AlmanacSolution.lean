import FlankResult

/- New entry point for this extension. Bucciotti's prior bound is imported
   unmodified via TwoSidedEntry, in the original GeneralThree namespace. -/
namespace AlmanacSubmission

theorem strengthened_lower (n : ℕ) (w : Almanac.Word n)
    (hw : Almanac.IsSuperpermutation n w) :
    Flank.allSizes n ≤ w.length := Flank.all_words n w hw

/-- Gain over the exact earlier bound, as a natural number of letters. -/
theorem quantitative (m : ℕ) (hm : 6 ≤ m) (w : Almanac.Word (3*m+1))
    (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    GeneralThree.secondBound (3*m+1) +
    ⌈((3*m).factorial:ℚ)/((GeneralAlt.publicReturn m:ℚ)^2*((3*m:ℕ):ℚ)^6)⌉₊ ≤ w.length := by
  have h := Flank.versus65 m hm
  have hle := (Flank.strict65 m hm).le
  apply le_trans _ (Flank.all_words _ w hw)
  rw [add_comm, ← Nat.le_sub_iff_add_le hle, Nat.ceil_le, Nat.cast_sub hle]
  linarith

theorem uniform_gain (m : ℕ) (hm : 6 ≤ m) :
    GeneralThree.secondBound (3*m+1) +
    ⌈16*((3*m).factorial:ℚ)/((3*m:ℕ):ℚ)^10⌉₊ ≤ Flank.allSizes (3*m+1) := by
  have hle := (Flank.strict65 m hm).le
  rw [add_comm, ← Nat.le_sub_iff_add_le hle, Nat.ceil_le, Nat.cast_sub hle]
  have h := Flank.versus65 m hm
  have hr : 0 < (GeneralAlt.publicReturn m:ℚ) := by
    exact_mod_cast (show 0 < GeneralAlt.publicReturn m by have := Flank.order_ge m hm; omega)
  have hs : 0 < ((3*m:ℕ):ℚ) := by exact_mod_cast (show 0 < 3*m by omega)
  refine le_trans ?_ (le_sub_iff_add_le.mpr (by rw [add_comm]; exact h))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hmax : 4*(GeneralAlt.publicReturn m:ℚ) ≤ ((3*m:ℕ):ℚ)^2 := by
    exact_mod_cast (show 4*GeneralAlt.publicReturn m ≤ (3*m)^2 from
      SuperpermutationBounds.ChainReturns.returnZero_quadratic (by omega))
  have h' := mul_self_le_mul_self (by positivity) hmax
  have h'' := mul_le_mul_of_nonneg_right h'
    (show 0 ≤ ((3*m:ℕ):ℚ)^6*((3*m).factorial:ℚ) by positivity)
  linarith only [h'']

end AlmanacSubmission
#print axioms AlmanacSubmission.strengthened_lower
#print axioms AlmanacSubmission.quantitative
#print axioms AlmanacSubmission.uniform_gain
