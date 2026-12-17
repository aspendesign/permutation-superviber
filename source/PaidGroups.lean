module

public import PaidMotif

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def Alternate (x y : ℕ) : List ℕ → Prop
  | [] => True
  | z :: zs => z = x ∧ Alternate y x zs

theorem alternate_unique {xs ys : List ℕ} {x y : ℕ}
    (hx : Alternate x y xs) (hy : Alternate x y ys) (hlen : xs.length = ys.length) :
    xs = ys := by
  induction xs generalizing ys x y with
  | nil => simpa using hlen.symm
  | cons z zs ih =>
    cases ys with
    | nil => simp at hlen
    | cons a as =>
      obtain ⟨rfl,hx⟩ := hx
      obtain ⟨rfl,hy⟩ := hy
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact congrArg (List.cons _) (ih hx hy hlen)

theorem alternate_lengths (x y k : ℕ) : Alternate x y (alternatingLengths x y k) := by
  induction k with
  | zero => simp [alternatingLengths, Alternate]
  | succ k ih => simp [alternatingLengths, Alternate, ih]

theorem alternate_head (x y k : ℕ) : (alternatingLengths x y k).head? = some x := by
  cases k <;> rfl

theorem alternate_last (x y k : ℕ) : (alternatingLengths x y k).getLast? = some x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [alternatingLengths, List.getLast?_cons, ih]

def Joined (b : ℕ) (xs : List (List ℕ)) : Prop :=
  ∀ pre post x y, xs = pre ++ x :: y :: post →
    x.getLast? = some (b-1) ∧ y.head? = some (b-1)

theorem joined_has_end {b : ℕ} {xs : List (List ℕ)} {x : List ℕ}
    (hjoin : Joined b xs) (hlen : 2 ≤ xs.length) (hx : x ∈ xs) :
    x.head? = some (b-1) ∨ x.getLast? = some (b-1) := by
  obtain ⟨pre, post, he⟩ := List.mem_iff_append.mp hx
  cases pre with
  | nil =>
    cases post with
    | nil => simp [he] at hlen
    | cons y ys => exact Or.inr (hjoin [] ys x y (by simpa using he)).1
  | cons y ys =>
    let p := y :: ys
    have hp : p ≠ [] := by simp [p]
    have hsplit := List.dropLast_append_getLast hp
    have he' : xs = p.dropLast ++ p.getLast hp :: x :: post := by
      calc
        xs = p ++ x :: post := he
        _ = (p.dropLast ++ [p.getLast hp]) ++ x :: post := by rw [hsplit]
        _ = _ := by simp [List.append_assoc]
    exact Or.inl (hjoin p.dropLast post (p.getLast hp) x he').2

/-- All pieces in a full linked group have the same orientation. For the
first piece, use its final symbol; for the others, use the first symbol. -/
theorem full_joined_group {b R : ℕ} (hb : 1 ≤ b) (hR : 1 ≤ R)
    {xs : List (List ℕ)} (hlen : 2 ≤ xs.length) (hjoin : Joined b xs)
    (hfull : ∀ x ∈ xs, x.length = 2*R-1 ∧
      (Alternate (b-1) b x ∨ Alternate b (b-1) x)) :
    xs = List.replicate xs.length (piece b R) := by
  apply List.eq_replicate_of_mem
  intro x hx
  obtain ⟨hl, hh⟩ := hfull x hx
  rcases hh with h | h
  · exact alternate_unique h (alternate_lengths _ _ _) (hl.trans (piece_length b R hR).symm)
  · have hlen' : x.length = (alternatingLengths b (b-1) (R-1)).length := by
      simp only [alternatingLengths_length]
      omega
    have he := alternate_unique h (alternate_lengths _ _ _) hlen'
    rcases joined_has_end hjoin hlen hx with hh | hh
    · rw [he, alternate_head] at hh
      exact False.elim (by have := Option.some.inj hh; omega)
    · rw [he, alternate_last] at hh
      exact False.elim (by have := Option.some.inj hh; omega)

/-- This accepts any certified cap, geometric order or a smaller literal
collision, and lifts it to the actual full-group exclusion. -/
theorem no_full_group (s b R r : ℕ) (hb : 1 ≤ b) (hR : 1 ≤ R) (hr : 2 ≤ r)
    {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b R) r) d)
    (he : ls = pre ++ xs.flatten ++ post) (hpost : post ≠ [])
    (hlen : xs.length = r) (hjoin : Joined b xs)
    (hfull : ∀ x ∈ xs, x.length = 2*R-1 ∧
      (Alternate (b-1) b x ∨ Alternate b (b-1) x)) : False := by
  have hx := full_joined_group hb hR (by omega) hjoin hfull
  rw [hx, hlen] at he
  apply hcap
  exact blocks_factor (by omega) hpost hreal he

end PaidMotif
#print axioms PaidMotif.no_full_group
