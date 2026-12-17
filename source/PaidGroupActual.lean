module

public import PaidGroups
public import ParityGroupCount

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

theorem no_full_length_run (s b R r : ℕ) (hb : 1 ≤ b) (hR : 1 ≤ R) (hr : 2 ≤ r)
    {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b R) r) d)
    (he : ls = pre ++ xs.flatten ++ post) (hp : post ≠ [])
    (hjoin : Joined b xs)
    (halt : ∀ x ∈ xs, Alternate (b-1) b x ∨ Alternate b (b-1) x) :
    ParityGroupCount.NoRun (2*R-1) r (xs.map List.length) := by
  intro left right heq
  have heq' : xs.map List.length = left ++ (List.replicate r (2*R-1) ++ right) := by
    simpa only [List.append_assoc] using heq
  obtain ⟨preXs, rest, hs, hleft, hrest⟩ := List.map_eq_append_iff.mp heq'
  obtain ⟨mid, postXs, hrst, hmid, hright⟩ := List.map_eq_append_iff.mp hrest
  have hsplit : xs = preXs ++ mid ++ postXs := by simp [hs, hrst, List.append_assoc]
  have hlen : mid.length = r := by
    simpa using congrArg List.length hmid
  have hjoin' : Joined b mid := by
    intro before after x y h
    apply hjoin (preXs ++ before) (after ++ postXs)
    simp [hsplit,h,List.append_assoc]
  have hfull : ∀ x ∈ mid, x.length = 2*R-1 ∧
      (Alternate (b-1) b x ∨ Alternate b (b-1) x) := by
    intro x hx
    have hm : x.length ∈ List.replicate r (2*R-1) := hmid ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    exact ⟨(List.mem_replicate.mp hm).2, halt x (by simp [hsplit,hx])⟩
  exact no_full_group s b R r hb hR hr hreal hcap
    (pre := pre ++ preXs.flatten) (post := postXs.flatten ++ post)
    (by simp [he,hsplit,List.append_assoc]) (by simp [hp]) hlen hjoin' hfull

theorem last_of_alternate {xs : List ℕ} {x y z : ℕ}
    (h : Alternate x y xs) (hl : xs.getLast? = some z) :
    z = if xs.length % 2 = 1 then x else y := by
  induction xs generalizing x y z with
  | nil => simp at hl
  | cons a rest ih =>
    obtain ⟨ha,ht⟩ := h
    cases rest with
    | nil =>
      simpa [List.getLast?_cons, ha, eq_comm] using hl
    | cons b bs =>
      have h := ih ht (by simpa [List.getLast?_cons] using hl)
      simp only [List.length_cons] at *
      split_ifs at h ⊢ <;> omega

theorem joined_internal_odd {b : ℕ} (hb : 1 ≤ b)
    {xs before after : List (List ℕ)} {x : List ℕ}
    (hjoin : Joined b xs) (he : xs = before ++ x :: after)
    (hl : before ≠ []) (hr : after ≠ [])
    (halt : Alternate (b-1) b x ∨ Alternate b (b-1) x) :
    x.length % 2 = 1 := by
  have hs := List.dropLast_append_getLast hl
  have he' : xs = before.dropLast ++ before.getLast hl :: x :: after := by
    calc
      xs = before ++ x :: after := he
      _ = (before.dropLast ++ [before.getLast hl]) ++ x :: after := by rw [hs]
      _ = _ := by simp [List.append_assoc]
  have hh : x.head? = some (b-1) :=
    (hjoin before.dropLast after (before.getLast hl) x he').2
  have hh' : x.getLast? = some (b-1) := by
    cases after with
    | nil => contradiction
    | cons y ys => exact (hjoin before ys x y he).1
  rcases halt with h | h
  · have hlast := last_of_alternate h hh'
    split_ifs at hlast with hodd
    · exact hodd
    · omega
  · cases x with
    | nil => simp at hh
    | cons a rest =>
      have h0 := h.1
      simp at hh
      omega

/-- For actual group geometry, an interior piece below the odd cap loses
at least two chains, rather than merely losing one. -/
theorem short_internal_loses_two {b R : ℕ} (hb : 1 ≤ b)
    {xs before after : List (List ℕ)} {x : List ℕ}
    (hjoin : Joined b xs) (he : xs = before ++ x :: after)
    (hl : before ≠ []) (hr : after ≠ []) (hs : x.length < 2*R-1)
    (halt : Alternate (b-1) b x ∨ Alternate b (b-1) x) :
    x.length ≤ 2*R-1-2 := by
  have hh := joined_internal_odd hb hjoin he hl hr halt
  omega

/-- A full group mass bound on an actual factor of a light segment. The
only presentation hypothesis is its subdivision into alternating pieces. -/
theorem actual_group_mass (s b R r : ℕ) (hb : 1 ≤ b) (hR : 2 ≤ R) (hr : 2 ≤ r)
    {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b R) r) d)
    (he : ls = pre ++ xs.flatten ++ post) (hp : post ≠ [])
    (hjoin : Joined b xs)
    (hsize : ∀ x ∈ xs, x.length ≤ 2*R-1)
    (halt : ∀ x ∈ xs, Alternate (b-1) b x ∨ Alternate b (b-1) x) :
    (r : ℚ)*((xs.map List.length).sum : ℚ) ≤
      ((r : ℚ)*(2*R-1 : ℕ)-2)*xs.length + 2*((r : ℚ)-1) := by
  apply ParityGroupCount.of_local_interior (2*R-1) r (by omega) hr xs List.length
    (no_full_length_run s b R r hb (by omega) hr hreal hcap he hp hjoin halt) hsize
  intro before after x hx hf hg
  have hm : x ∈ xs := by simp [hx]
  by_cases hfull : x.length = 2*R-1
  · exact Or.inl hfull
  · exact Or.inr (short_internal_loses_two hb hjoin hx hf hg
      (lt_of_le_of_ne (hsize x hm) hfull) (halt x hm))

end PaidMotif
#print axioms PaidMotif.no_full_length_run
#print axioms PaidMotif.short_internal_loses_two

#print axioms PaidMotif.actual_group_mass
