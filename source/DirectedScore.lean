module

public import pairs.TwoClassification

@[expose] public section

namespace DirectedPacking
open ChainReturns

def left (m : ℕ) (c : Chunk) : Prop :=
  c = .pair (twoMax m) (twoThreshold m - 2) ∨
  c = .pair (twoMax m - 1) (twoThreshold m - 2) ∨
  c = .single (twoThreshold m)

def right (m : ℕ) (c : Chunk) : Prop :=
  c = .pair (twoMax m) (twoThreshold m - 2) ∨
  c = .pair (twoMax m) (twoThreshold m - 3)

instance (m : ℕ) (c : Chunk) : Decidable (left m c) := by unfold left; infer_instance
instance (m : ℕ) (c : Chunk) : Decidable (right m c) := by unfold right; infer_instance

def potential (m : ℕ) (c : Chunk) : ℚ := if left m c then 2 else 0
def score (m : ℕ) (c : Chunk) : ℚ :=
  2 * c.tile.loss (twoMean m) - c.tile.chains

theorem potential_bounds (m : ℕ) (c : Chunk) :
    0 ≤ potential m c ∧ potential m c ≤ 2 := by
  unfold potential; split <;> norm_num

/-- A slightly stronger classification than merely positive loss. -/
theorem localScore (m : ℕ) (hm : 4 ≤ m) (c : Chunk) (hc : TwoInterior m c) :
    (if left m c then (if right m c then -2 else 0)
      else (if right m c then 0 else 2)) ≤ score m c := by
  have hv : 3 ≤ twoThreshold m := by dsimp [twoThreshold]; nlinarith
  have hb : 1 ≤ twoMax m := by dsimp [twoMax]; nlinarith
  have hdist : twoMax m = twoThreshold m + m := by
    unfold twoMax twoThreshold; ring
  have hmean := twoMean_twice m
  have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm
  have hdistQ : (twoMax m : ℚ) = (twoThreshold m : ℚ) + m := by exact_mod_cast hdist
  have hm0 := twoMean_threshold m (by omega)
  cases c with
  | single x =>
    change x ≤ twoThreshold m at hc
    by_cases hx : x = twoThreshold m
    · subst x
      simp [left, right, score, Chunk.tile, Tile.loss]
      linarith
    · have hx' : x + 1 ≤ twoThreshold m := by omega
      have hxQ : (x : ℚ) + 1 ≤ twoThreshold m := by exact_mod_cast hx'
      simp [left, right, hx, score, Chunk.tile, Tile.loss]
      linarith
  | pair x y =>
    change x ≤ twoMax m ∧ twoThreshold m < x ∧ y ≤ twoThreshold m - 1 ∧
      (twoThreshold m + 2 ≤ x → y ≤ twoThreshold m - 2) at hc
    by_cases hZ : x = twoMax m ∧ y = twoThreshold m - 2
    · rcases hZ with ⟨rfl,rfl⟩
      simp [left, right, score, Chunk.tile, Tile.loss]
      linarith
    by_cases hA : x = twoMax m - 1 ∧ y = twoThreshold m - 2
    · rcases hA with ⟨rfl,rfl⟩
      have hne : twoMax m - 1 ≠ twoMax m := by omega
      simp [left, right, score, Chunk.tile, Tile.loss, hne, Nat.cast_sub hb]
      linarith
    by_cases hB : x = twoMax m ∧ y = twoThreshold m - 3
    · rcases hB with ⟨rfl,rfl⟩
      have hne : twoThreshold m - 3 ≠ twoThreshold m - 2 := by omega
      have hv2 : 2 ≤ twoThreshold m := by omega
      simp [left, right, score, Chunk.tile, Tile.loss, hne, Nat.cast_sub hv]
      rw [Nat.cast_sub hv2] at hmean
      linarith
    · have hs : x + y + 2 ≤ twoMax m + (twoThreshold m - 2) := by
        by_cases ht : twoThreshold m + 2 ≤ x
        · have hy := hc.2.2.2 ht
          omega
        · omega
      have hsQ : (x : ℚ) + y + 2 ≤ (twoMax m : ℚ) + (twoThreshold m - 2 : ℕ) := by
        exact_mod_cast hs
      simp [left, right, hZ, hA, hB, score, Chunk.tile, Tile.loss]
      linarith

theorem first_score (m : ℕ) (hm : 4 ≤ m) (x : Chunk) (hx : TwoInterior m x) :
    -(potential m x) ≤ score m x := by
  have h := localScore m hm x hx
  by_cases hl : left m x <;> by_cases hr : right m x <;>
    simp [potential, hl, hr] at * <;> linarith

theorem transition_score (m : ℕ) (hm : 4 ≤ m) (x y : Chunk)
    (hy : TwoInterior m y) (h : ¬(left m x ∧ right m y)) :
    potential m x - potential m y ≤ score m y := by
  have hs := localScore m hm y hy
  by_cases hx : left m x <;> by_cases hl : left m y <;> by_cases hr : right m y <;>
    simp [potential, hx, hl, hr] at * <;> linarith

def noEdges (m : ℕ) (cs : List Chunk) : Prop :=
  ∀ pre x y post, cs = pre ++ x :: y :: post → ¬(left m x ∧ right m y)

theorem noEdges_tail {m : ℕ} {x : Chunk} {xs : List Chunk}
    (h : noEdges m (x :: xs)) : noEdges m xs := by
  intro pre u v post he
  exact h (x::pre) u v post (by simp [he])

theorem walk_score (m : ℕ) (hm : 4 ≤ m) (prev : Chunk) (rest : List Chunk)
    (hi : ∀ x ∈ rest, TwoInterior m x) (he : noEdges m (prev :: rest)) :
    potential m prev - 2 ≤ (rest.map (score m)).sum := by
  induction rest generalizing prev with
  | nil => simpa using (potential_bounds m prev).2
  | cons x xs ih =>
    have h₁ := transition_score m hm prev x (hi x (by simp))
      (he [] prev x xs (by simp))
    have h₂ := ih x (fun t ht => hi t (by simp [ht])) (noEdges_tail he)
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem total_score (m : ℕ) (hm : 4 ≤ m) (cs : List Chunk)
    (hi : ∀ x ∈ cs, TwoInterior m x) (he : noEdges m cs) :
    -2 ≤ (cs.map (score m)).sum := by
  cases cs with
  | nil => simp
  | cons x xs =>
    have h₁ := first_score m hm x (hi x (by simp))
    have h₂ := walk_score m hm x xs (fun t ht => hi t (by simp [ht])) he
    simp only [List.map_cons, List.sum_cons]
    linarith

end DirectedPacking
#print axioms DirectedPacking.total_score
