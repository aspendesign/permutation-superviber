module

public import PaidSplitLedger

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def goodMark (b : ℕ) (xs : List ℕ) : ℕ :=
  if xs.all (fun x => decide (Binary b x)) then 1 else 0

def goodCount (b : ℕ) (gs : List (List ℕ)) : ℕ := (gs.map (goodMark b)).sum

theorem badChars_append (b : ℕ) (x y : List ℕ) :
    badChars b (x++y) = badChars b x + badChars b y := by simp [badChars]

theorem badChars_zero (b : ℕ) (x : List ℕ) (h : ∀ a∈x, Binary b a) :
    badChars b x = 0 := by
  induction x with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    change badChar b a + badChars b as = 0
    simp [badChar,ha,ht]

theorem mark_good (b : ℕ) (g : List ℕ) (h : ∀ x∈g, Binary b x) :
    goodMark b g = 1 := by
  have hh : g.all (fun x => decide (Binary b x)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    exact decide_eq_true (h x hx)
  simp [goodMark, hh]

theorem mark_single_bad (b x : ℕ) (h : ¬Binary b x) :
    goodMark b [x] = 0 := by simp [goodMark,h]

theorem sum_good_bad (b : ℕ) (gs : List (List ℕ))
    (hn : ∀ g∈gs, g ≠ []) (hg : ∀ g∈gs, g.IsChain (fun x y => groupRel b x y)) :
    goodCount b gs + badChars b gs.flatten = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hi := ih (fun x hx => hn x (by simp [hx])) (fun x hx => hg x (by simp [hx]))
    have hmark : goodMark b g + badChars b g = 1 := by
      rcases good_chain_or_single b g (hn g (by simp)) (hg g (by simp)) with h | ⟨x,rfl,h⟩
      · rw [mark_good b g h,badChars_zero b g h]
      · rw [mark_single_bad b x h]; simp [badChars,badChar,h]
    change goodMark b g + goodCount b gs + badChars b (g ++ gs.flatten) = _
    rw [badChars_append,List.length_cons]
    omega

theorem sum_group_bounds (b : ℕ) (r C E : ℚ) (gs : List (List ℕ))
    (h : ∀ g ∈ gs, r*(g.length : ℚ) ≤
      C*(edgeCount (nearEdge b) g : ℚ) + (C+E)*(goodMark b g : ℚ) +
        r*(badChars b g : ℚ)) :
    r*(gs.flatten.length : ℚ) ≤
      C*((gs.map (edgeCount (nearEdge b))).sum : ℚ) + (C+E)*(goodCount b gs : ℚ) +
        r*(badChars b gs.flatten : ℚ) := by
  induction gs with
  | nil => simp [badChars,goodCount]
  | cons g gs ih =>
    have hhead := h g (by simp)
    have htail := ih (fun x hx => h x (by simp [hx]))
    simp only [goodCount,List.flatten_cons,List.length_append,List.map_cons,List.sum_cons,
      badChars_append,Nat.cast_add,mul_add] at *
    linarith

/-- All of the group costs on a given chain factor can now be combined
without a supplied count of the groups or of the removed chains. -/
theorem segment_ledger (s b R r : ℕ) (hb : 1 ≤ b) (hR : 2 ≤ R) (hr : 2 ≤ r)
    {ls d pre post mid : List ℕ} (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b R) r) d)
    (he : ls = pre ++ mid ++ post) (hp : post ≠ [])
    (hsize : ∀ g ∈ mid.splitBy (groupRel b), ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    let U := badChars b mid
    let J := edgeCount (nearEdge b) mid
    let Z := edgeCount (zeroEdge b) mid
    let C : ℚ := (r : ℚ)*(2*R-1 : ℕ)-2
    let E : ℚ := 2*((r : ℚ)-1)
    (r : ℚ)*mid.length ≤ C*J+(C+E)*(U+Z+1)+(r:ℚ)*U := by
  intro U J Z C E
  let gs := mid.splitBy (groupRel b)
  have hn (g) (hg : g ∈ gs) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hc (g) (hg : g ∈ gs) : g.IsChain (fun x y => groupRel b x y) :=
    List.isChain_of_mem_splitBy hg
  have hf : gs.flatten = mid := List.flatten_splitBy _ _
  have hlocal : ∀ g∈gs, (r:ℚ)*g.length ≤
      C*(edgeCount (nearEdge b) g : ℚ) + (C+E)*(goodMark b g : ℚ) +
       (r:ℚ)*(badChars b g : ℚ) := by
    intro g hm
    rcases good_chain_or_single b g (hn g hm) (hc g hm) with hh | ⟨x,rfl,hx⟩
    · obtain ⟨gl,gr,hg⟩ := List.mem_iff_append.mp hm
      have hmf : mid = gl.flatten ++ g ++ gr.flatten := by
        rw [← hf,hg]
        simp [List.append_assoc]
      have hl : ls = (pre ++ gl.flatten) ++ g ++ (gr.flatten ++ post) := by
        simp [he,hmf,List.append_assoc]
      have H := actual_split_group_mass s b R r hb hR hr hreal hcap
        hl (by simp [hp]) hh (hc g hm) (hsize g hm)
      rw [split_count _ _ (hn g hm), alt_edge_count b g hh (hc g hm)] at H
      rw [mark_good b g hh,badChars_zero b g hh]
      push_cast at H ⊢
      dsimp [C,E] at *
      linarith
    · simp [mark_single_bad b x hx,edgeCount,badChars,badChar,hx]
  have H := sum_group_bounds b r C E gs hlocal
  have HJ := edge_flatten (nearEdge b) gs
  have HU := sum_good_bad b gs hn hc
  rw [hf] at H HJ HU
  have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hRQ : (3 : ℚ) ≤ (2*R-1 : ℕ) := by exact_mod_cast (show 3 ≤ 2*R-1 by omega)
  have hC : 0 ≤ C := by
    dsimp [C]
    nlinarith
  have hE : 0 ≤ E := by dsimp [E]; linarith
  have HJQ : ((gs.map (edgeCount (nearEdge b))).sum : ℚ) ≤ J := by
    dsimp [J]
    exact_mod_cast HJ
  have hG : goodCount b gs ≤ U+Z+1 := by
    by_cases hm : mid = []
    · simp [gs,goodCount,hm]
    · have ht := split_count (groupRel b) mid hm
      have hbnd := bad_edges_bound b mid
      change gs.length = _ at ht
      dsimp [U,Z]
      omega
  have HGQ : (goodCount b gs : ℚ) ≤ (U+Z+1 : ℕ) := by exact_mod_cast hG
  have dJ := mul_le_mul_of_nonneg_left HJQ hC
  have dG := mul_le_mul_of_nonneg_left HGQ (add_nonneg hC hE)
  dsimp [U] at *
  push_cast at dG ⊢
  linarith

end PaidMotif
#print axioms PaidMotif.segment_ledger
