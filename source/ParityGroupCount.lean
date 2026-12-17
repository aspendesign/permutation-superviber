module

public import pairs.GreedyChunks

@[expose] public section

namespace ParityGroupCount
open _root_.ChainReturns

def NoRun (d r : ℕ) (xs : List ℕ) : Prop :=
  ∀ pre post, xs ≠ pre ++ List.replicate r d ++ post

def marker (d x : ℕ) : ℚ := if x = d then 0 else 1

theorem marker_count (d r : ℕ) (hr : 0 < r) (xs : List ℕ)
    (h : NoRun d r xs) :
    (xs.length : ℚ) + 1 ≤ r * ((xs.map (marker d)).sum + 1) := by
  have hz : ShortZeroRuns r (xs.map (marker d)) := by
    apply shortZeroRuns_of_map
    intro pre mid post he hm
    have heq : mid = List.replicate mid.length d := by
      apply List.eq_replicate_of_mem
      intro x hx
      have hmx := hm x hx
      by_contra hne
      simp [marker, hne] at hmx
    by_contra! hlen
    have hf : List.replicate mid.length d =
        List.replicate r d ++ List.replicate (mid.length-r) d := by
      rw [← List.replicate_add, Nat.add_sub_of_le hlen]
    apply h pre (List.replicate (mid.length-r) d ++ post)
    calc
      xs = pre ++ mid ++ post := he
      _ = pre ++ List.replicate mid.length d ++ post :=
        congrArg (fun xs => pre ++ xs ++ post) heq
      _ = _ := by rw [hf]; simp only [List.append_assoc]
  have hp : ∀ x ∈ xs.map (marker d), x = 0 ∨ (1 : ℚ) ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    unfold marker
    split <;> norm_num
  have hs := separatedLosses_of_shortZeroRuns (xs.map (marker d)) hp hz
  have hm := hs.length_loss (by norm_num : (0 : ℚ) ≤ 1)
  simpa using hm

theorem marker_payment (d : ℕ) (hd : 2 ≤ d) (xs : List ℕ)
    (h : ∀ x ∈ xs, x = d ∨ x ≤ d-2) :
    (xs.sum : ℚ) + 2*(xs.map (marker d)).sum ≤ (d : ℚ)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hx : (x : ℚ) + 2*marker d x ≤ d := by
      rcases h x (by simp) with he | hs
      · simp [he, marker]
      · have hn : x ≠ d := by omega
        have hq : (x : ℚ) + 2 ≤ d := by exact_mod_cast (show x+2 ≤ d by omega)
        simpa [marker, hn] using hq
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one]
    linarith

/-- Each shorter interior piece incurs a two-unit loss. A run cap then
provides a direct mass bound, with one allowance at the group endpoints. -/
theorem interior_group_count (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    (xs : List ℕ) (h : NoRun d r xs)
    (hsize : ∀ x ∈ xs, x = d ∨ x ≤ d-2) :
    (r : ℚ)*(xs.sum : ℚ) ≤ ((r : ℚ)*d-2)*xs.length + 2*((r : ℚ)-1) := by
  have hn := marker_count d r (by omega) xs h
  have hp := marker_payment d hd xs hsize
  have ha := mul_le_mul_of_nonneg_left hp (show (0 : ℚ) ≤ r by positivity)
  linarith

theorem short_end_payment (d r : ℕ) (_hd : 2 ≤ d) (hr : 2 ≤ r)
    (xs : List ℕ) (hsize : ∀ x ∈ xs, x < d) :
    (r : ℚ)*(xs.sum : ℚ) ≤ ((r : ℚ)*d-2)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hsize y (by simp [hy]))
    have hx : (x : ℚ) + 1 ≤ d := by exact_mod_cast (hsize x (by simp))
    have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
    have ha := mul_le_mul_of_nonneg_left hx (show (0 : ℚ) ≤ r by positivity)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith

/-- Trimming a short end cannot cost a second group allowance. -/
theorem group_count (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    (left core right : List ℕ)
    (h : NoRun d r core) (hc : ∀ x ∈ core, x = d ∨ x ≤ d-2)
    (hl : ∀ x ∈ left, x < d) (hR : ∀ x ∈ right, x < d) :
    let xs := left ++ core ++ right
    (r : ℚ)*(xs.sum : ℚ) ≤ ((r : ℚ)*d-2)*xs.length + 2*((r : ℚ)-1) := by
  have h1 := short_end_payment d r hd hr left hl
  have h2 := interior_group_count d r hd hr core h hc
  have h3 := short_end_payment d r hd hr right hR
  simp only [List.sum_append, List.length_append, Nat.cast_add, mul_add]
  linarith

theorem NoRun.mid {d r : ℕ} {xs left middle right : List ℕ}
    (h : NoRun d r xs) (he : xs = left ++ middle ++ right) : NoRun d r middle := by
  intro pre post hp
  exact h (left ++ pre) (post ++ right) (by simp [he,hp,List.append_assoc])

/-- The group length inequality accepts the interior hypothesis directly.
A full endpoint stays in the core; a short endpoint pays for itself. -/
theorem of_local_interior {α : Type} (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    (xs : List α) (size : α → ℕ)
    (h : NoRun d r (xs.map size)) (hbound : ∀ x ∈ xs, size x ≤ d)
    (hlocal : ∀ before after x, xs = before ++ x :: after →
      before ≠ [] → after ≠ [] → size x = d ∨ size x ≤ d-2) :
    (r : ℚ)*((xs.map size).sum : ℚ) ≤ ((r : ℚ)*d-2)*xs.length + 2*((r : ℚ)-1) := by
  cases xs with
  | nil =>
    have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
    simp
    linarith
  | cons a rest =>
    by_cases hrest : rest = []
    · subst rest
      have hb : (size a : ℚ) ≤ d := by exact_mod_cast hbound a (by simp)
      have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
      have hm := mul_le_mul_of_nonneg_left hb (show (0:ℚ) ≤ r by positivity)
      simp
      linarith
    let b := rest.getLast hrest
    let cs := rest.dropLast
    have he : a :: rest = [a] ++ cs ++ [b] := by
      simpa [b,cs] using congrArg (List.cons a) (List.dropLast_append_getLast hrest).symm
    have hin : ∀ x ∈ cs, size x = d ∨ size x ≤ d-2 := by
      intro x hx
      obtain ⟨pre,post,hp⟩ := List.mem_iff_append.mp hx
      exact hlocal ([a]++pre) (post++[b]) x (by simp [he,hp,List.append_assoc])
        (by simp) (by simp)
    let cl := if size a = d then [] else [a]
    let cr := if size b = d then [] else [b]
    let cm := (if size a = d then [a] else []) ++ cs ++ (if size b = d then [b] else [])
    have hsplit : a :: rest = cl ++ cm ++ cr := by
      by_cases ha : size a = d <;> by_cases hb : size b = d <;>
        simpa [cl,cm,cr,ha,hb,List.append_assoc] using he
    have hleft : ∀ x ∈ cl.map size, x < d := by
      have hab := hbound a (by simp)
      by_cases ha : size a = d <;> simp [cl,ha] <;> omega
    have hright : ∀ x ∈ cr.map size, x < d := by
      have hbb := hbound b (by simp [he])
      by_cases hb : size b = d <;> simp [cr,hb] <;> omega
    have hmid : ∀ x ∈ cm.map size, x = d ∨ x ≤ d-2 := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      by_cases ha : size a = d <;> by_cases hb : size b = d
      all_goals
        simp only [cm, ha, hb, ↓reduceIte, List.mem_append, List.mem_singleton,
          List.nil_append, List.append_nil] at hz
      · rcases hz with (rfl | hz) | rfl
        · exact Or.inl ha
        · exact hin _ hz
        · exact Or.inl hb
      · rcases hz with rfl | hz
        · exact Or.inl ha
        · exact hin _ hz
      · rcases hz with hz | rfl
        · exact hin _ hz
        · exact Or.inl hb
      · exact hin _ hz
    have hmap : (a :: rest).map size = cl.map size ++ cm.map size ++ cr.map size := by
      rw [hsplit]
      simp
    have hs := group_count d r hd hr (cl.map size) (cm.map size) (cr.map size)
      (h.mid hmap) hmid hleft hright
    rw [← hmap] at hs
    simpa using hs

end ParityGroupCount
#print axioms ParityGroupCount.group_count
