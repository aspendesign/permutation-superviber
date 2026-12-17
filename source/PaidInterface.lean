module

public import PaidWholeLedger
public import InteriorCut

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def interior (xs : List ℕ) := (xs.drop 1).take (xs.length - 2)

theorem interior_length (xs : List ℕ) : (interior xs).length = xs.length-2 := by
  simp only [interior,List.length_take,List.length_drop]
  omega

theorem interior_at (xs : List ℕ) (i : ℕ) (hi : i < xs.length-2) :
    deficitAt (interior xs) i = deficitAt xs (i+1) := by
  unfold deficitAt interior
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  congr 2
  omega

theorem edge_eq_sum (f : ℕ → ℕ → ℕ) (xs : List ℕ) :
    edgeCount f xs = ∑ i ∈ Finset.range (xs.length-1),
      f (deficitAt xs i) (deficitAt xs (i+1)) := by
  induction xs with
  | nil => simp [edgeCount]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeCount]
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.sum_range_succ',edgeCount] at *
      rw [ih]
      simp only [deficitAt,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.getD_some,Nat.add_assoc]
      exact Nat.add_comm _ _

theorem edge_zero_interior (b : ℕ) (ls : List ℕ) :
    edgeCount (zeroEdge b) (interior ls) = doubleMaxCount b ls := by
  rw [edge_eq_sum,interior_length,show ls.length-2-1=ls.length-3 by omega]
  unfold doubleMaxCount
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [interior_at ls i (by omega),interior_at ls (i+1) (by omega)]
  rfl

theorem edge_near_interior (b : ℕ) (ls : List ℕ) :
    edgeCount (nearEdge b) (interior ls) = doubleNearMaxCount b ls := by
  rw [edge_eq_sum,interior_length,show ls.length-2-1=ls.length-3 by omega]
  unfold doubleNearMaxCount
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [interior_at ls i (by omega),interior_at ls (i+1) (by omega)]
  rfl

theorem badChar_eq (b x : ℕ) (hx : x≤b) (hb : 1≤b) :
    badChar b x = if b-x ≤ 1 then 0 else 1 := by
  unfold badChar Binary
  split_ifs <;> omega

theorem bad_chars_interior (b : ℕ) (ls : List ℕ) (hb : 1≤b)
    (hbound : ∀ x∈ls, x≤b) :
    badChars b (interior ls) = removedCount (interiorLosses b ls) := by
  rw [removedCount_eq_sum,interiorLosses_length]
  unfold badChars
  rw [← sum_range_deficitAt (badChar b),interior_length]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [interior_at ls i h,interiorLosses_at b ls i h]
  exact badChar_eq b _ (hbound _ (deficitAt_mem _ _ (by omega))) hb

theorem binary_rank (xs : List ℕ) (hb : ∀ x∈xs, x≤1) (hc : xs.IsChain (· ≠ ·)) :
    binaryPrefixLength xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := hb x (by simp)
    cases rest with
    | nil => simp [binaryPrefixLength,hx]
    | cons y ys =>
      have hy := hb y (by simp)
      have hne := (List.isChain_cons_cons.mp hc).1
      have ht := ih (fun z hz => hb z (by simp [hz])) hc.tail
      rw [binaryPrefixLength]
      simp only [hx,hy,true_and,ite_true,ht,List.length_cons,Nat.add_comm]
      split_ifs <;> omega

theorem bounded_middle {d : ℕ} {xs pre mid post : List ℕ}
    (h : BoundedAlternation d xs) (he : xs = pre ++ mid ++ post) :
    BoundedAlternation d mid := by
  rw [he] at h
  have h1 := h.drop pre.length
  have h2 : BoundedAlternation d (mid ++ post) := by
    simpa [List.append_assoc] using h1
  have h3 := h2.take mid.length
  simpa using h3

theorem chain_piece_cap (b R : ℕ) (hb : 1≤b) (hR : 1≤R) {ls : List ℕ}
    (h : BoundedAlternation (2*R-1) (interiorLosses b ls)) :
    ∀ g ∈ (interior ls).splitBy (groupRel b), ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1 := by
  intro g hg x hx
  obtain ⟨gp,gq,he⟩ := List.mem_iff_append.mp hg
  obtain ⟨xp,xq,he'⟩ := List.mem_iff_append.mp hx
  have hg1 : interior ls = gp.flatten ++ g ++ gq.flatten := by
    have hh := congrArg List.flatten he
    simpa [List.append_assoc] using hh
  have hx1 : g = xp.flatten ++ x ++ xq.flatten := by
    have hh := congrArg List.flatten he'
    simpa [List.append_assoc] using hh
  have hmid : interior ls = (gp.flatten++xp.flatten) ++ x ++ (xq.flatten++gq.flatten) := by
    simp [hg1,hx1,List.append_assoc]
  have hi : interiorLosses b ls = (gp.flatten++xp.flatten).map (fun z => b-z) ++
      x.map (fun z => b-z) ++ (xq.flatten++gq.flatten).map (fun z => b-z) := by
    change (interior ls).map _ = _
    rw [hmid]
    simp
  have hh := (bounded_middle h hi).prefix
  rcases good_chain_or_single b g (List.ne_nil_of_mem_splitBy hg)
      (List.isChain_of_mem_splitBy hg) with hbin | ⟨a,rfl,ha⟩
  · have hbase (z) (hz : z ∈ x) : Binary b z := by
      apply hbin z
      simp [hx1,hz]
    have hb' : ∀ z∈x.map (fun z => b-z), z≤1 := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      rcases hbase a ha with hh | hh <;> omega
    have hc : x.IsChain (· ≠ ·) :=
      (List.isChain_of_mem_splitBy hx).imp (by intro a c h; simpa [altRel] using h)
    have hbinbound : ∀ a∈x, a≤b := by
      intro a ha
      rcases hbase a ha with hh | hh <;> omega
    have ht : (x.map (fun z => b-z)).IsChain (· ≠ ·) := by
      apply (List.isChain_map _).mpr
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc ⊢
      intro a c pref suff ee
      have ha := hbinbound a (by simp [ee])
      have hcc := hbinbound c (by simp [ee])
      have hne := hc ee
      omega
    rw [binary_rank _ hb' ht,List.length_map] at hh
    exact hh
  · simp [List.splitBy_of_isChain] at hx
    simp [hx]
    omega

end PaidMotif
#print axioms PaidMotif.chain_piece_cap
