import ReturnLedger

/- This rational version of the word transfer adapts FlankBound.lean,
   which uses Bucciotti's PaidBranchFinish (Apache-2.0). -/
namespace Descent
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
open Flank (actualAvoid interior_decomp Flanked)
set_option maxHeartbeats 1800000

theorem params (b : ℕ) (D E : ℚ) (hd : 16≤D) (he : 0≤E) (he1 : E+1≤D) :
    (b:ℚ)+1 ≤ interceptPrice b D E ∧ interceptPrice b D E ≤ (b:ℚ)+2 ∧
      2*(b:ℚ)-2 ≤ slope b D ∧ 4*(b:ℚ) ≤ 2*interceptPrice b D E+slope b D := by
  have hc : (0:ℚ) < D := by linarith
  have hp : 0 ≤ (1+E)/(2*D) := by positivity
  have hp' : (1+E)/(2*D) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  have ht : 1/(D:ℚ) ≤ 1 := (div_le_one hc).2 (by linarith)
  dsimp [interceptPrice,slope]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem admissible (m : ℕ) (D E : ℚ) (hm : 6≤m) (hd : 16≤D) (he : 0≤E) (he1 : E+1≤D) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1-1)
      (interceptPrice (2*m-1) D E) (slope (2*m-1) D) := by
  let b := 2*m-1
  obtain ⟨hp,hp',ht,hs⟩ := params b D E hd he he1
  have hb : (7:ℚ) ≤ b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have ht' : 0<slope b D := by linarith
  have hS : (8:ℚ) ≤ ((3*m+1-1:ℕ):ℚ)-4 := by
    rw [Nat.add_sub_cancel]; push_cast
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hS (le_of_lt ht')
  exact ⟨by omega, by linarith, by linarith, ht', by linarith⟩

theorem sumBound (m R : ℕ) (hm : 6 ≤ m) (hr : 12≤R) {w : ℚ} (hw : 0≤w) (hw1 : w≤1/2)
    (hpair : GeneralAlt.Both m R)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains (3*m-2) ls segment.deficitString)
    (avoid : Flanked (2*m-1) R ls) (core : Core (2*m-1) R w ls)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*interceptPrice (2*m-1) (rate R w) (extra w) +
      slope (2*m-1) (rate R w)*((ls.length:ℚ)-1) := by
  obtain ⟨hd,hE,hE1⟩ := budget R hr hw hw1
  have H := actual_segment_returnAvoidance (by omega : 7≤3*m) segment
  have hp' : period (3*m) = 2*m := by simp [period]
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  obtain ⟨hprice,_,_,hprices⟩ := params b (rate R w) (extra w) hd hE hE1
  by_cases htwo : 2≤ls.length
  · have hb := chain_bound_of_basic (by rw [hp']; omega) hreal hpos H.basic htwo
    rw [hp'] at hb
    by_cases hthree : 3≤ls.length
    · have ht := fourChainTrap_of_universal hreal (H.residueZero (by omega))
      rw [hp'] at ht
      have HH : BoundedAlternation (2*R-1) (interiorLosses b ls) := by
        obtain ⟨h₁,h₂⟩ := hpair segment
        exact GeneralAlt.interiorCut (by omega) (by dsimp [b]; omega) hb hreal
          (by simpa [b,show 2*m-1-1=2*m-2 by omega] using h₁)
          (by simpa [b,show 2*m-1-1=2*m-2 by omega] using h₂)
      obtain ⟨pre,post,hpost,he⟩ := interior_decomp ls hthree
      have Hcount := packingCount b R (by dsimp [b]; omega) hr hw hw1 avoid core hpost
        he (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact toPrices b (rate R w) (extra w) (by linarith) ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*interceptPrice b (rate R w) (extra w) + slope b (rate R w)*((2:ℚ)-1)
      rw [show (2:ℚ)-1=1 by norm_num,mul_one]
      linarith only [hq,hprices]
  · have hlen : ls.length = 1 := by
      have := List.length_pos_iff.mpr hne
      omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
    have hx : (x:ℚ) ≤ (b:ℚ)+1 := by
      have hh := hpb x (by simp)
      exact_mod_cast (show x≤b+1 by dsimp [b]; omega)
    simp only [List.sum_singleton,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.cast_one,sub_self,mul_zero,add_zero]
    linarith


/-- Choose the actual order whenever it is at least five. -/
noncomputable def returnCap (m : ℕ) (hm : 6≤m) : ℕ :=
  let a := orderOf (cellNormalization (3*m) (by omega)
    (cells (2*m-1) (GeneralAlt.publicReturn m-3)))
  if 5≤a then a else 5*a

theorem returnCap_spec (m : ℕ) (hm : 6≤m) :
    5 ≤ returnCap m hm ∧
    (cellNormalization (3*m) (by omega) (cells (2*m-1) (GeneralAlt.publicReturn m-3)))^(returnCap m hm) = 1 := by
  let x := cellNormalization (3*m) (by omega) (cells (2*m-1) (GeneralAlt.publicReturn m-3))
  have hpos := orderOf_pos x
  change 5 ≤ (if 5 ≤ orderOf x then orderOf x else 5*orderOf x) ∧
    x ^ (if 5 ≤ orderOf x then orderOf x else 5*orderOf x) = 1
  split_ifs
  · exact ⟨by omega,pow_orderOf_eq_one _⟩
  · refine ⟨by omega, ?_⟩
    rw [Nat.mul_comm 5 (orderOf x),pow_mul,pow_orderOf_eq_one,one_pow]

theorem radius_ge (m : ℕ) (hm : 6≤m) (hne : m ≠ 7) : 12 ≤ GeneralAlt.publicReturn m := by
  change 12 ≤ SuperpermutationBounds.ChainReturns.returnZero (3*m)
  unfold SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h7
  · omega
  · obtain ⟨hu,hun,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec
      (by omega : 2≤3*m) h7
    let u := SuperpermutationBounds.ChainReturns.inverseSeven (3*m)
    change 12 ≤ u*(3*m-u)
    have hx : 1≤u := hu
    have hy : 1≤3*m-u := by dsimp [u]; omega
    have ht : u+(3*m-u) = 3*m := by omega
    nlinarith [Nat.mul_le_mul hx hy]

noncomputable def reduction (m n : ℕ) (hm : 6≤m) :=
  2 / ratio n (returnCap m hm) (GeneralAlt.publicReturn m)

theorem reduction_bounds (m n : ℕ) (hm : 6≤m) :
    0 ≤ reduction m n hm ∧ reduction m n hm ≤ 1/2 := by
  have hR := Flank.order_ge m hm
  have hr := (returnCap_spec m hm).1
  have h := (ratio_lower n (returnCap m hm) (GeneralAlt.publicReturn m) (by omega) (by omega)).1
  have h5 : (5:ℚ) ≤ returnCap m hm := by exact_mod_cast hr
  have h4 : 4 ≤ ratio n (returnCap m hm) (GeneralAlt.publicReturn m) := by linarith
  unfold reduction
  exact ⟨by positivity,(div_le_iff₀ (by linarith)).2 (by linarith)⟩

theorem packing (m n : ℕ) (hm : 6≤m) (hne : m ≠ 7) :
    let R := GeneralAlt.publicReturn m
    let w := reduction m n hm
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (interceptPrice (2*m-1) (rate R w) (extra w)) (slope (2*m-1) (rate R w)) := by
  intro R w P hP segment
  change ChainPacking (3*m-2) (interceptPrice (2*m-1) (rate R w) (extra w))
    (slope (2*m-1) (rate R w)) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have hR := radius_ge m hm hne
  have hfl : Flanked (2*m-1) R (chainLengths (3*m-2) gaps) :=
    actualAvoid m hm rfl segment hrz (by omega)
  obtain ⟨hr,hx⟩ := returnCap_spec m hm
  have hcore := actual_core (3*m) (2*m-1) R (by omega) (by omega) hR n (returnCap m hm) hr hx
    (by
      have ht := alternating_pair_power m (by omega) (by omega : 7≤3*m)
      rw [show 2*m-1-1=2*m-2 by omega]
      apply reversed_pair_return
      simpa only [mul_assoc] using ht) segment hrz
  obtain ⟨hw,hw1⟩ := reduction_bounds m n hm
  have H := sumBound m R hm hR hw hw1 (GeneralAlt.public_both m (by omega))
    segment hrz hfl hcore (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  dsimp [w]
  linarith

noncomputable def lower (m n : ℕ) (hm : 6≤m) : ℕ :=
  let R := GeneralAlt.publicReturn m
  let w := reduction m n hm
  SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
    (interceptPrice (2*m-1) (rate R w) (extra w)) (slope (2*m-1) (rate R w))

/-- Every finite depth, for every covering word. Index n is the depth. -/
theorem word_lower (m n : ℕ) (hm : 6≤m) (hne : m ≠ 7)
    (word : Almanac.Word (3*m+1)) (hword : Almanac.IsSuperpermutation (3*m+1) word) :
    lower m n hm ≤ word.length := by
  obtain ⟨hw,hw1⟩ := reduction_bounds m n hm
  obtain ⟨hd,he,he1⟩ := budget _ (radius_ge m hm hne) hw hw1
  unfold lower
  dsimp only
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact admissible m _ _ hm hd he he1
  · exact packing m n hm hne
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hword p hp hl
    exact ⟨u,v,h.symm⟩
end Descent
#print axioms Descent.word_lower
