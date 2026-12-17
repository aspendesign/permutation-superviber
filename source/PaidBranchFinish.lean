import PaidBranch

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def HasPaidCap (m R r : ℕ) : Prop :=
  ∀ {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp),
      ¬ CellFactor (3*m-2) (repeatedCells (cells (2*m-1) R) r) segment.deficitString

theorem params_bounds (b R r : ℕ) (hR : 3≤R) (hr : 2≤r) :
    (b:ℚ)+1 ≤ priceP b R r ∧ priceP b R r ≤ (b:ℚ)+2 ∧
      2*(b:ℚ)-2 ≤ priceT b R r ∧ 4*(b:ℚ) ≤ 2*priceP b R r+priceT b R r := by
  obtain ⟨hc, hcr, he0, her⟩ := coeffs R r hR hr
  have hrQ : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hRQ : (5:ℚ) ≤ (2*R-1 : ℕ) := by exact_mod_cast (show 5≤2*R-1 by omega)
  have hmul := mul_le_mul_of_nonneg_left hRQ (show (0:ℚ) ≤ r by positivity)
  have hce : (r:ℚ)+E r ≤ C R r := by dsimp [C,E]; linarith
  have hp : 0 ≤ ((r:ℚ)+E r)/(2*C R r) := by positivity
  have hp' : ((r:ℚ)+E r)/(2*C R r) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  have ht : (r:ℚ)/C R r ≤ 1 := (div_le_one hc).2 hcr
  have he : ((r:ℚ)+E r)/(2*C R r) * 2 - (r:ℚ)/C R r = E r / C R r := by
    field_simp [ne_of_gt hc]
    ring
  have he' : 0 ≤ E r/C R r := div_nonneg he0 (le_of_lt hc)
  dsimp [priceP,priceT]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem paid_admissible (m R r : ℕ) (hm : 4≤m) (hR : 3≤R) (hr : 2≤r) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1-1)
      (priceP (2*m-1) R r) (priceT (2*m-1) R r) := by
  let b := 2*m-1
  obtain ⟨hp,hp',ht,hs⟩ := params_bounds b R r hR hr
  have hb : (7:ℚ) ≤ b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have ht' : 0<priceT b R r := by linarith
  have hS : (8:ℚ) ≤ ((3*m+1-1:ℕ):ℚ)-4 := by
    rw [Nat.add_sub_cancel]; push_cast
    have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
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
    simp only [interior,List.drop_succ_cons,List.drop_zero,hlen,← List.dropLast_eq_take,
      List.cons_append,List.nil_append]
    rw [List.dropLast_append_getLast]

theorem chain_sum_paid (m R r : ℕ) (hm : 4≤m) (hR : 3≤R) (hr : 2≤r)
    (hpair : GeneralAlt.Both m R) (hcap : HasPaidCap m R r)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains (3*m-2) ls segment.deficitString)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*priceP (2*m-1) R r +
      priceT (2*m-1) R r*((ls.length:ℚ)-1) := by
  have H := actual_segment_returnAvoidance (by omega : 7≤3*m) segment
  have hp' : period (3*m) = 2*m := by simp [period]
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  obtain ⟨hprice,_,_,hprices⟩ := params_bounds b R r hR hr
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
      have Hcount := paid_chain_count (3*m) b R r (by dsimp [b]; omega) hR hr hreal
        (hcap segment) he hpost (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact from_count b R r hR hr ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*priceP b R r + priceT b R r*((2:ℚ)-1)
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

theorem packing_paid (m R r : ℕ) (hm : 4≤m) (hR : 3≤R) (hr : 2≤r)
    (hpair : GeneralAlt.Both m R) (hcap : HasPaidCap m R r) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (priceP (2*m-1) R r) (priceT (2*m-1) R r) := by
  intro P hP segment
  change ChainPacking (3*m-2) (priceP (2*m-1) R r) (priceT (2*m-1) R r) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have H := chain_sum_paid m R r hm hR hr hpair hcap segment hrz
    (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  linarith

theorem actual_paid_word (m R r : ℕ) (hm : 4≤m) (hR : 3≤R) (hr : 2≤r)
    (hpair : GeneralAlt.Both m R) (hcap : HasPaidCap m R r)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (priceP (2*m-1) R r) (priceT (2*m-1) R r) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact paid_admissible m R r hm hR hr
  · exact packing_paid m R r hm hR hr hpair hcap
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hw p hp hl
    exact ⟨u,v,h.symm⟩

end PaidMotif
#print axioms PaidMotif.actual_paid_word
