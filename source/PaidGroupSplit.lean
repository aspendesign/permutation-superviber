module

public import PaidGroupActual
public import Mathlib.Data.List.SplitBy

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def Binary (b x : ℕ) : Prop := x = b-1 ∨ x = b
instance (b x : ℕ) : Decidable (Binary b x) := by unfold Binary; infer_instance

def groupRel (b x y : ℕ) : Bool :=
  decide (Binary b x ∧ Binary b y ∧ ¬ (x = b ∧ y = b))

def altRel (x y : ℕ) : Bool := decide (x ≠ y)

theorem alternate_of_head {xs : List ℕ} {x y : ℕ}
    (hbin : ∀ a ∈ xs, a = x ∨ a = y) (hchain : xs.IsChain (· ≠ ·))
    (hhead : xs.head? = some x) : Alternate x y xs := by
  induction xs generalizing x y with
  | nil => simp [Alternate]
  | cons a rest ih =>
    have ha : a = x := by simpa using hhead
    subst a
    constructor
    · rfl
    · cases rest with
      | nil => simp [Alternate]
      | cons c cs =>
        have hne := (List.isChain_cons_cons.mp hchain).1
        have hc : c = y := by
          rcases hbin c (by simp) with h | h
          · exact False.elim (hne h.symm)
          · exact h
        exact ih (fun z hz => (hbin z (by simp [hz])).symm) hchain.tail (by simpa using hc)

theorem alternate_in_split {b : ℕ} {g piece : List ℕ}
    (hbin : ∀ x ∈ g, Binary b x) (hp : piece ∈ g.splitBy altRel) :
    Alternate (b-1) b piece ∨ Alternate b (b-1) piece := by
  have hb : ∀ x ∈ piece, Binary b x := by
    intro x hx
    apply hbin x
    rw [← List.flatten_splitBy altRel g]
    exact List.mem_flatten.mpr ⟨piece, hp, hx⟩
  have hchain : piece.IsChain (· ≠ ·) :=
    (List.isChain_of_mem_splitBy hp).imp (by intro x y h; simpa [altRel] using h)
  cases piece with
  | nil => simp [Alternate]
  | cons a rest =>
    rcases hb a (by simp) with h | h
    · exact Or.inl (alternate_of_head hb hchain (by simpa using h))
    · exact Or.inr (alternate_of_head (fun x hx => (hb x hx).symm) hchain (by simpa using h))

theorem joined_of_split {b : ℕ} {g : List ℕ} (hg : g.IsChain (fun x y => groupRel b x y)) :
    Joined b (g.splitBy altRel) := by
  intro pre post x y hs
  have hlocal : ∃ hx hy, altRel (x.getLast hx) (y.head hy) = false :=
    (List.isChain_iff_forall_rel_of_append_cons_cons.mp
      (List.isChain_getLast_head_splitBy altRel g)) hs
  obtain ⟨hx,hy,hfalse⟩ := hlocal
  have hxy : x ++ y <:+: g := by
    refine ⟨pre.flatten, post.flatten, ?_⟩
    have h := congrArg List.flatten hs
    simpa [List.append_assoc] using h.symm
  have hrel := (hg.infix hxy).rel_getLast_head_of_append hx hy
  have hsame : x.getLast hx = y.head hy := by simpa [altRel] using hfalse
  have hm : Binary b (x.getLast hx) ∧ Binary b (y.head hy) ∧
      ¬ (x.getLast hx = b ∧ y.head hy = b) := of_decide_eq_true hrel
  have hxl : x.getLast hx = b-1 := by
    rcases hm.1 with h | h
    · exact h
    · exact False.elim (hm.2.2 ⟨h,hsame.symm.trans h⟩)
  have hyl := hsame.symm.trans hxl
  have hxo : x.getLast? = some (x.getLast hx) := List.getLast?_eq_some_getLast hx
  have hyo : y.head? = some (y.head hy) := List.head?_eq_some_head hy
  rw [hxl] at hxo
  rw [hyl] at hyo
  exact ⟨hxo,hyo⟩

/-- From an actual binary segment with no 00 cut, automatically construct
the alternating subdivision needed by the one-group theorem. -/
theorem actual_split_group_mass (s b R r : ℕ) (hb : 1 ≤ b) (hR : 2 ≤ R) (hr : 2 ≤ r)
    {ls d pre post g : List ℕ} (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b R) r) d)
    (he : ls = pre ++ g ++ post) (hp : post ≠ [])
    (hbin : ∀ x ∈ g, Binary b x) (hgood : g.IsChain (fun x y => groupRel b x y))
    (hsize : ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    (r : ℚ)*g.length ≤
      ((r : ℚ)*(2*R-1 : ℕ)-2)*(g.splitBy altRel).length + 2*((r : ℚ)-1) := by
  have H := actual_group_mass s b R r hb hR hr hreal hcap
    (xs := g.splitBy altRel) (by simpa using he) hp (joined_of_split hgood) hsize
    (fun x hx => alternate_in_split hbin hx)
  rw [← List.length_flatten, List.flatten_splitBy] at H
  exact H

end PaidMotif
#print axioms PaidMotif.actual_split_group_mass
