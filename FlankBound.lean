import FlankLedger
import FlankGeometry

/- The bridge to words adapts PaidBranchFinish.lean by Bruno Bucciotti
   (Apache-2.0). This version uses the three flanked exclusions instead
   of a motif order. The upstream transfer is unchanged. -/
namespace Flank
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
set_option maxHeartbeats 1200000

def creditSize (R : ℕ) := if 11 ≤ R then 6 else 3
def width (R : ℕ) := 2*R-1-creditSize R

theorem budget (R : ℕ) (h : 6 ≤ R) : Budget R (width R) (creditSize R) := by
  refine ⟨h, ?_, ?_, ?_⟩ <;> unfold width creditSize <;> split_ifs <;> omega

theorem order_ge (m : ℕ) (hm : 6 ≤ m) : 6 ≤ GeneralAlt.publicReturn m := by
  let s := 3*m
  change 6 ≤ SuperpermutationBounds.ChainReturns.returnZero s
  have hs : 18 ≤ s := by dsimp [s]; omega
  unfold SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h7
  · omega
  · obtain ⟨hu,hun,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec (by omega : 2≤s) h7
    let u := SuperpermutationBounds.ChainReturns.inverseSeven s
    change 6 ≤ u*(s-u)
    by_cases h : 6≤u
    · have H := Nat.mul_le_mul h (show 1 ≤ s-u by dsimp [u]; omega)
      simpa using H
    · have H := Nat.mul_le_mul (show 1≤u by exact hu) (show 6 ≤ s-u by omega)
      simpa using H

theorem params (b D K : ℕ) (hd : 2+2*K ≤ D) :
    (b:ℚ)+1 ≤ interceptPrice b D K ∧ interceptPrice b D K ≤ (b:ℚ)+2 ∧
      2*(b:ℚ)-2 ≤ slope b D ∧ 4*(b:ℚ) ≤ 2*interceptPrice b D K+slope b D := by
  have hq : (2:ℚ)+2*K ≤ D := by exact_mod_cast hd
  have hc : (0:ℚ) < D := by linarith
  have hp : 0 ≤ (1+2*(K:ℚ))/(2*D) := by positivity
  have hp' : (1+2*(K:ℚ))/(2*D) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  have ht : 1/(D:ℚ) ≤ 1 := (div_le_one hc).2 (by linarith)
  dsimp [interceptPrice,slope]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem admissible (m D K : ℕ) (hm : 6≤m) (hd : 2+2*K ≤ D) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1-1)
      (interceptPrice (2*m-1) D K) (slope (2*m-1) D) := by
  let b := 2*m-1
  obtain ⟨hp,hp',ht,hs⟩ := params b D K hd
  have hb : (7:ℚ) ≤ b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have ht' : 0<slope b D := by linarith
  have hS : (8:ℚ) ≤ ((3*m+1-1:ℕ):ℚ)-4 := by
    rw [Nat.add_sub_cancel]; push_cast
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hS (le_of_lt ht')
  exact ⟨by omega, by linarith, by linarith, ht', by linarith⟩

theorem interior_decomp (ls : List ℕ) (h : 3≤ls.length) :
    ∃ pre post, post ≠ [] ∧ ls = pre ++ interior ls ++ post := by
  cases ls with
  | nil => simp at h
  | cons a xs =>
    have hx : xs ≠ [] := by intro he; simp [he] at h
    refine ⟨[a],[xs.getLast hx],by simp,?_⟩
    have hlen : (a::xs).length-2 = xs.length-1 := by simp [List.length_cons]
    simp only [PaidMotif.interior,List.drop_succ_cons,List.drop_zero,hlen,← List.dropLast_eq_take,
      List.cons_append,List.nil_append]
    rw [List.dropLast_append_getLast]

theorem sumBound (m R D K : ℕ) (hm : 6 ≤ m) (cfg : Budget R D K)
    (hpair : GeneralAlt.Both m R)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains (3*m-2) ls segment.deficitString)
    (avoid : Flanked (2*m-1) R ls)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*interceptPrice (2*m-1) D K +
      slope (2*m-1) D*((ls.length:ℚ)-1) := by
  have hR := cfg.large
  have H := actual_segment_returnAvoidance (by omega : 7≤3*m) segment
  have hp' : period (3*m) = 2*m := by simp [period]
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  obtain ⟨hprice,_,_,hprices⟩ := params b D K cfg.cheap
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
      have Hcount := packingCount b R D K (by dsimp [b]; omega) cfg avoid
        he (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact toPrices b D K cfg.cheap ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*interceptPrice b D K + slope b D*((2:ℚ)-1)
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


theorem packing (m : ℕ) (hm : 6 ≤ m) :
    let R := GeneralAlt.publicReturn m
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (interceptPrice (2*m-1) (width R) (creditSize R)) (slope (2*m-1) (width R)) := by
  intro R P hP segment
  change ChainPacking (3*m-2) (interceptPrice (2*m-1) (width R) (creditSize R))
    (slope (2*m-1) (width R)) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have hR := order_ge m hm
  have hfl : Flanked (2*m-1) R (chainLengths (3*m-2) gaps) :=
    actualAvoid m hm rfl segment hrz (by omega)
  have H := sumBound m R _ _ hm (budget R hR) (GeneralAlt.public_both m (by omega))
    segment hrz hfl (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  linarith

noncomputable def lower (m : ℕ) : ℕ :=
  let R := GeneralAlt.publicReturn m
  SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
    (interceptPrice (2*m-1) (width R) (creditSize R)) (slope (2*m-1) (width R))

/-- Applies to all covering words, with no restriction on overlaps or repeated factors. -/
theorem word_lower (m : ℕ) (hm : 6 ≤ m)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    lower m ≤ w.length := by
  unfold lower
  dsimp only
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact admissible m _ _ hm (budget _ (order_ge m hm)).cheap
  · exact packing m hm
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hw p hp hl
    exact ⟨u,v,h.symm⟩

end Flank
#print axioms Flank.word_lower
