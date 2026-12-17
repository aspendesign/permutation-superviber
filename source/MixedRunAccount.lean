import Mathlib.Tactic

namespace MixedStrips

/-- Last run uses a dummy following cost of one. Earlier costs are the
total positive loss in the actual separator to the next run. -/
structure Run where
  size : ℕ
  afterCost : ℕ

def prefixRank (d : ℕ) : List Run → ℕ
  | [] => 0
  | x :: tail => if x.size = d then
      1 + (if x.afterCost = 1 then prefixRank d tail else 0)
    else 0

def NoThreeFull (d : ℕ) (xs : List Run) : Prop :=
  ∀ pre x y z post, xs = pre ++ x :: y :: z :: post →
    ¬ (x.size = d ∧ x.afterCost = 1 ∧ y.size = d ∧ y.afterCost = 1 ∧ z.size = d)

theorem NoThreeFull.tail {d : ℕ} {x : Run} {xs : List Run}
    (h : NoThreeFull d (x::xs)) : NoThreeFull d xs := by
  intro pre a b c post e
  exact h (x::pre) a b c post (by simp [e])

theorem prefixRank_le (d : ℕ) (xs : List Run) (h : NoThreeFull d xs) :
    prefixRank d xs ≤ 2 := by
  cases xs with
  | nil => simp [prefixRank]
  | cons x xs =>
    cases xs with
    | nil => simp only [prefixRank]; split_ifs <;> omega
    | cons y xs =>
      cases xs with
      | nil => simp only [prefixRank]; split_ifs <;> omega
      | cons z zs =>
        have hh := h [] x y z zs (by simp)
        simp only [prefixRank]
        split_ifs <;> omega

theorem local_score (d : ℕ) (hd : 1 ≤ d) (x : Run) (tail : List Run)
    (hs : x.size ≤ d) (hc : 1 ≤ x.afterCost) (ht : prefixRank d tail ≤ 2) :
    3*x.size + prefixRank d tail ≤ (3*d-1) + 2*(x.afterCost-1) + prefixRank d (x::tail) := by
  simp only [prefixRank]
  split_ifs <;> omega

def mass (xs : List Run) : ℕ := (xs.map Run.size).sum
def extraGapCost (xs : List Run) : ℕ := (xs.map (fun x => x.afterCost-1)).sum

/-- Telescoping a rank bounded by two proves the entire stripe subtotal
without counting groups of runs separately. -/
theorem summed_score (d : ℕ) (hd : 1 ≤ d) (xs : List Run)
    (hs : ∀ x∈xs, x.size ≤ d) (hc : ∀ x∈xs, 1 ≤ x.afterCost)
    (h : NoThreeFull d xs) :
    3*mass xs ≤ (3*d-1)*xs.length + 2*extraGapCost xs + prefixRank d xs := by
  induction xs with
  | nil => simp [mass,extraGapCost,prefixRank]
  | cons x tail ih =>
    have ht := h.tail
    have hp := local_score d hd x tail (hs x (by simp)) (hc x (by simp)) (prefixRank_le d tail ht)
    have hsum := ih (fun a ha => hs a (by simp [ha])) (fun a ha => hc a (by simp [ha])) ht
    simp only [mass,extraGapCost,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem extraGapCost_reserve (xs : List Run) (hc : ∀ x∈xs, 1 ≤ x.afterCost) :
    extraGapCost xs + xs.length = (xs.map Run.afterCost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun a ha => hc a (by simp [ha]))
    have h := hc x (by simp)
    simp only [extraGapCost,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- L is the real total paid loss; the list of after-costs includes at most
one extra dummy unit. -/
theorem counted_runs (d L : ℕ) (hd : 1 ≤ d) (xs : List Run)
    (hs : ∀ x∈xs, x.size ≤ d) (hc : ∀ x∈xs, 1 ≤ x.afterCost)
    (h : NoThreeFull d xs) (hcost : (xs.map Run.afterCost).sum ≤ L+1) :
    3*mass xs ≤ (3*d-1)*L + 3*d + 1 := by
  have H := summed_score d hd xs hs hc h
  have hp := prefixRank_le d xs h
  have hg := extraGapCost_reserve xs hc
  have hn : xs.length ≤ L+1 := by omega
  have hmul := Nat.mul_le_mul_left (3*d-3) hn
  have he : 3*d-1 = (3*d-3)+2 := by omega
  rw [he,Nat.add_mul] at H
  rw [Nat.mul_add, Nat.mul_one] at hmul
  rw [he,Nat.add_mul]
  omega

end MixedStrips
#print axioms MixedStrips.counted_runs
