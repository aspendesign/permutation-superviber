module

public import PaidGroupSplit

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def edgeCount (c : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => c a b + edgeCount c (b :: xs)

def missed (rel : ℕ → ℕ → Bool) (a b : ℕ) : ℕ :=
  if rel a b then 0 else 1

def badChar (b x : ℕ) : ℕ := if Binary b x then 0 else 1
def badChars (b : ℕ) (xs : List ℕ) : ℕ := (xs.map (badChar b)).sum
def zeroEdge (b x y : ℕ) : ℕ := if x=b ∧ y=b then 1 else 0
def nearEdge (b x y : ℕ) : ℕ := if x=b-1 ∧ y=b-1 then 1 else 0

theorem loop_count (rel : ℕ → ℕ → Bool) (xs : List ℕ) (x : ℕ)
    (curr : List ℕ) (done : List (List ℕ)) :
    (List.splitBy.loop rel xs x curr done).length =
      done.length + edgeCount (missed rel) (x :: xs) + 1 := by
  induction xs generalizing x curr done with
  | nil => simp [List.splitBy.loop, edgeCount]
  | cons y ys ih =>
    cases h : rel x y <;>
      simp [List.splitBy.loop,h,missed,edgeCount,ih] <;> omega

theorem split_count (rel : ℕ → ℕ → Bool) (xs : List ℕ) (hne : xs ≠ []) :
    (xs.splitBy rel).length = edgeCount (missed rel) xs + 1 := by
  cases xs with
  | nil => contradiction
  | cons x xs => simpa [List.splitBy] using loop_count rel xs x [] []

theorem edge_append (c : ℕ → ℕ → ℕ) (xs ys : List ℕ) :
    edgeCount c xs + edgeCount c ys ≤ edgeCount c (xs ++ ys) := by
  induction xs with
  | nil => simp [edgeCount]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys <;> simp [edgeCount]
    | cons b bs => simp only [List.cons_append,edgeCount] at *; omega

theorem edge_flatten (c : ℕ → ℕ → ℕ) (gs : List (List ℕ)) :
    (gs.map (edgeCount c)).sum ≤ edgeCount c gs.flatten := by
  induction gs with
  | nil => simp [edgeCount]
  | cons g gs ih =>
    have h := edge_append c g gs.flatten
    simp only [List.flatten_cons,List.map_cons,List.sum_cons]
    omega

theorem bad_edge_pay (b x y : ℕ) :
    missed (groupRel b) x y ≤ badChar b x + badChar b y + zeroEdge b x y := by
  unfold missed groupRel badChar zeroEdge
  split_ifs <;> simp_all <;> omega

theorem total_bad_edges (b x : ℕ) (xs : List ℕ) :
    edgeCount (missed (groupRel b)) (x :: xs) + badChar b x ≤
      2*badChars b (x :: xs) + edgeCount (zeroEdge b) (x :: xs) := by
  induction xs generalizing x with
  | nil => simp [badChars,edgeCount]; omega
  | cons y ys ih =>
    have h := bad_edge_pay b x y
    have ht := ih y
    simp only [edgeCount, badChars, List.map_cons,List.sum_cons] at *
    omega

theorem bad_edges_bound (b : ℕ) (xs : List ℕ) :
    edgeCount (missed (groupRel b)) xs ≤ 2*badChars b xs + edgeCount (zeroEdge b) xs := by
  cases xs with
  | nil => simp [edgeCount,badChars]
  | cons x xs => have h := total_bad_edges b x xs; omega

theorem good_chain_or_single (b : ℕ) (gs : List ℕ)
    (hne : gs ≠ []) (h : gs.IsChain (fun x y => groupRel b x y)) :
    (∀ x∈gs, Binary b x) ∨ (∃ x, gs = [x] ∧ ¬Binary b x) := by
  induction gs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases hh : Binary b a
      · left; simpa using hh
      · exact Or.inr ⟨a,rfl,hh⟩
    | cons z zs =>
      have hfront : Binary b a ∧ Binary b z ∧ ¬(a=b ∧ z=b) :=
        of_decide_eq_true (List.isChain_cons_cons.mp h).1
      rcases ih (by simp) h.tail with ht | ⟨c,hc,hcb⟩
      · exact Or.inl (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hfront.1; exact ht x (List.mem_cons.mpr hx))
      · have he : z = c := (List.cons.inj hc).1
        exact False.elim (hcb (he ▸ hfront.2.1))

theorem alt_missed_near (b x y : ℕ)
    (hx : Binary b x) (hy : Binary b y) (hr : groupRel b x y = true) :
    missed altRel x y = nearEdge b x y := by
  have h := of_decide_eq_true (p := Binary b x ∧ Binary b y ∧ ¬ (x=b ∧ y=b)) hr
  unfold Binary at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hh | hh <;>
    simp_all [missed,altRel,nearEdge] <;> omega

theorem alt_edge_count (b : ℕ) (xs : List ℕ)
    (hbin : ∀ x∈xs, Binary b x) (hg : xs.IsChain (fun x y => groupRel b x y)) :
    edgeCount (missed altRel) xs = edgeCount (nearEdge b) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      have h := alt_missed_near b x y (hbin x (by simp)) (hbin y (by simp))
        (List.isChain_cons_cons.mp hg).1
      simp only [edgeCount]
      rw [h,ih (fun z hz => hbin z (by simp [hz])) hg.tail]

end PaidMotif
#print axioms PaidMotif.bad_edges_bound
#print axioms PaidMotif.alt_edge_count
