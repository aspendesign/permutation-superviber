import FlankCount
import TightGeneral
import AlmanacDefs

/- Adapted under Apache-2.0 from Bucciotti's PaidWholeLedger, PaidBranch
   and PaidBranchFinish at d02b43bac4d60f4e546e176a00d728bef137ea7a.
   Changes: replace the repetition argument by a two-neighbour constraint,
   allow an independent endpoint cost, and derive the new prices. -/
namespace Flank
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
set_option maxHeartbeats 1200000

structure Budget (R D K : ℕ) : Prop where
  large : 6 ≤ R
  cheap : 2+2*K ≤ D
  lower : 2*R-7 ≤ D
  upper : 2*R-1 ≤ D+K

theorem weighted (b R D K : ℕ) (hb : 1 ≤ b) (cfg : Budget R D K)
    {ls pre post mid : List ℕ} (avoid : Flanked b R ls)
    (he : ls = pre ++ mid ++ post)
    (hsize : ∀ g ∈ mid.splitBy (groupRel b), ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    let U := badChars b mid
    let J := edgeCount (nearEdge b) mid
    let Z := edgeCount (zeroEdge b) mid
    let C : ℚ := D
    let E : ℚ := 2*K
    (mid.length:ℚ) ≤ C*J+(C+E)*(U+Z+1)+U := by
  intro U J Z C E
  let gs := mid.splitBy (groupRel b)
  have hn (g) (hg : g ∈ gs) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hc (g) (hg : g ∈ gs) : g.IsChain (fun x y => groupRel b x y) :=
    List.isChain_of_mem_splitBy hg
  have hf : gs.flatten = mid := List.flatten_splitBy _ _
  have hlocal : ∀ g∈gs, g.length ≤
      C*(edgeCount (nearEdge b) g : ℚ) + (C+E)*(goodMark b g : ℚ) +
       (badChars b g : ℚ) := by
    intro g hm
    rcases good_chain_or_single b g (hn g hm) (hc g hm) with hh | ⟨x,rfl,hx⟩
    · obtain ⟨gl,gr,hg⟩ := List.mem_iff_append.mp hm
      have hmf : mid = gl.flatten ++ g ++ gr.flatten := by
        rw [← hf,hg]
        simp [List.append_assoc]
      have hl : ls = (pre ++ gl.flatten) ++ g ++ (gr.flatten ++ post) := by
        simp [he,hmf,List.append_assoc]
      have hc' := hc g hm
      have HH := group_sum hb cfg.large cfg.cheap cfg.lower cfg.upper avoid
        (gs := g.splitBy altRel) (pre:=pre++gl.flatten) (post:=gr.flatten++post)
        (by simpa using hl) (joined_of_split hc' )
        (fun x hx => alternate_in_split hh hx) (hsize g hm)
      rw [List.flatten_splitBy,split_count _ _ (hn g hm),alt_edge_count b g hh hc'] at HH
      rw [mark_good b g hh,badChars_zero b g hh]
      have HT : (g.length:ℚ) ≤ (D:ℚ)*((edgeCount (nearEdge b) g:ℚ)+1)+2*(K:ℚ) := by
        exact_mod_cast HH
      dsimp [C,E]
      linarith
    · simp [mark_single_bad b x hx,edgeCount,badChars,badChar,hx]
  have H := sum_group_bounds b 1 C E gs (by simpa only [one_mul] using hlocal)
  have HJ := edge_flatten (nearEdge b) gs
  have HU := sum_good_bad b gs hn hc
  rw [hf] at H HJ HU
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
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


def interceptPrice (b D K : ℕ) : ℚ := b + 3/2 + (1+2*(K:ℚ))/(2*D)
def slope (b D : ℕ) : ℚ := 2*(b:ℚ)-1-1/(D:ℚ)

theorem packingCount (b R D K : ℕ) (hb : 7 ≤ b) (cfg : Budget R D K)
    {ls pre post : List ℕ} (avoid : Flanked b R ls)
    (he : ls = pre ++ interior ls ++ post)
    (hbound : ∀ x∈ls, 1≤x ∧ x≤b) (htrap : FourChainTrap b ls)
    (halt : BoundedAlternation (2*R-1) (interiorLosses b ls)) :
    ((ls.length-2 : ℕ):ℚ) ≤
      (D:ℚ) * ((2*lossMass b ls - (ls.length-3)+1 : ℕ):ℚ) + 2*(K:ℚ) := by
  let B : ℚ := ordinaryBadCount b ls
  let W : ℚ := oneCount ls
  let A : ℚ := excessWitness b ls
  let U := badChars b (interior ls)
  let Z := edgeCount (zeroEdge b) (interior ls)
  let J := edgeCount (nearEdge b) (interior ls)
  let N := 2*lossMass b ls - (ls.length-3)+1
  have HS := weighted b R D K (by omega) cfg avoid he
    (chain_piece_cap b R (by omega) (by have := cfg.large; omega) halt)
  change ((interior ls).length:ℚ) ≤ (D:ℚ)*J + ((D:ℚ)+2*K)*(U+Z+1)+U at HS
  rw [interior_length] at HS
  have hc : 0 ≤ (D:ℚ) := by positivity
  have he0 : 0 ≤ 2*(K:ℚ) := by positivity
  have hU : (U:ℚ) ≤ B+W := by
    dsimp [U,B,W]
    rw [bad_chars_interior b ls (by omega) (fun x hx => (hbound x hx).2)]
    exact_mod_cast interiorLosses_removed b ls
  have hZ : (Z:ℚ) ≤ 2*W := by
    dsimp [Z,W]; rw [edge_zero_interior]
    exact_mod_cast doubleMax_count_le_twice_singletons ls hbound htrap
  have hJ : (J:ℚ) ≤ A := by
    dsimp [J,A]; rw [edge_near_interior]
    exact_mod_cast doubleNearMax_count_le_excess (b:=b) (by omega) ls
  have hpay := weighted_defect_payment (b:=b) (by omega) ls hbound htrap
  have hN : 2*B+8*W+A+1 ≤ (N:ℚ) := by
    have hm : 4 ≤ b-3 := by omega
    have hn := Nat.mul_le_mul_right (oneCount ls) (show 8 ≤ 2*(b-3) by omega)
    have ht : 2*ordinaryBadCount b ls + 8*oneCount ls + excessWitness b ls + 1 ≤ N := by
      dsimp [N]
      omega
    dsimp [B,W,A]
    exact_mod_cast ht
  have hB : 2*(K:ℚ)+1 ≤ (D:ℚ) := by
    exact_mod_cast (show 2*K+1 ≤ D by have := cfg.cheap; omega)
  have hW : 3*(2*(K:ℚ))+1 ≤ 5*(D:ℚ) := by linarith
  have c := mul_le_mul_of_nonneg_left hJ hc
  have z := mul_le_mul_of_nonneg_left (show (U:ℚ)+Z+1≤B+3*W+1 by linarith)
    (add_nonneg hc he0)
  have n := mul_le_mul_of_nonneg_left hN hc
  have p := mul_le_mul_of_nonneg_right hB (show 0≤B by positivity)
  have w := mul_le_mul_of_nonneg_right hW (show 0≤W by positivity)
  change ((ls.length-2 : ℕ):ℚ) ≤ (D:ℚ)*(N:ℚ)+2*K
  linarith

theorem toPrices (b D K : ℕ) (hd : 2+2*K ≤ D)
    (ls : List ℕ) (hq : 3≤ls.length) (hbound : ∀ x∈ls, x≤b)
    (hn : ls.length-3≤2*lossMass b ls)
    (h : ((ls.length-2:ℕ):ℚ) ≤
      (D:ℚ)*((2*lossMass b ls-(ls.length-3)+1 : ℕ):ℚ)+2*K) :
    2*(ls.sum : ℚ) ≤ 2*interceptPrice b D K + slope b D*((ls.length:ℚ)-1) := by
  have hc : (0:ℚ) < D := by exact_mod_cast (show 0<D by omega)
  have hm := sum_add_chain_deficits b ls hbound
  have hmQ : (ls.sum:ℚ)+ (lossMass b ls:ℚ) = (b:ℚ)*ls.length := by exact_mod_cast hm
  rw [Nat.cast_sub (show 2≤ls.length by omega),Nat.cast_add,
    Nat.cast_sub hn,Nat.cast_sub hq] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ hc

  have heq : (D:ℚ) * (2*interceptPrice b D K + slope b D*((ls.length:ℚ)-1)) =
      (D:ℚ)*(2*(b:ℚ)-1)*(ls.length:ℚ) - ls.length +
        4*D + 2 + 2*K := by
    unfold interceptPrice slope
    field_simp [ne_of_gt hc]
    ring
  rw [heq]
  linarith only [h, congrArg (fun x : ℚ => (D:ℚ)*x) hmQ]

end Flank
