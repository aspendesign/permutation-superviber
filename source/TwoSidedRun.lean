import MixedRunAccount

namespace MixedStrips.TwoSided

def Zero (x : Run) : ℕ := if x.size=0 then 1 else 0
def Full (d : ℕ) (x : Run) : ℕ := if x.size=d then 1 else 0
def excess (x : Run) : ℕ := x.afterCost-1
def leftCharge (x : Run) : ℕ := Zero x+excess x

def zeroHead : List Run → ℕ
  | [] => 1
  | x::_ => Zero x

def zeros (xs : List Run) : ℕ := (xs.map Zero).sum
def fulls (d : ℕ) (xs : List Run) : ℕ := (xs.map (Full d)).sum

def NoInteriorFull (d : ℕ) (xs : List Run) : Prop :=
  ∀ pre x y z rest, xs=pre++x::y::z::rest →
    ¬ (0<x.size ∧ x.afterCost=1 ∧ y.size=d ∧ y.afterCost=1 ∧ 0<z.size)

theorem NoInteriorFull.tail {d : ℕ} {x : Run} {xs : List Run}
    (h : NoInteriorFull d (x::xs)) : NoInteriorFull d xs := by
  intro pre a b c post e
  exact h (x::pre) a b c post (by simp [e])

theorem localCharge (d : ℕ) (prev x : Run) (xs : List Run)
    (hc₁ : 1 ≤ prev.afterCost) (hc₂ : 1 ≤ x.afterCost)
    (h : NoInteriorFull d (prev::x::xs)) :
    Full d x ≤ leftCharge prev+excess x+zeroHead xs := by
  cases xs with
  | nil =>
    simp only [Full,zeroHead]
    split_ifs <;> omega
  | cons z zs =>
    have hh := h [] prev x z zs (by simp)
    simp only [Full,leftCharge,excess,zeroHead,Zero]
    split_ifs <;> omega

theorem full_count_with_boundary (d : ℕ) (prev : Run) (xs : List Run)
    (hp : 1 ≤ prev.afterCost)
    (hc : ∀ x∈xs, 1 ≤ x.afterCost)
    (h : NoInteriorFull d (prev::xs)) :
    fulls d xs+zeroHead xs ≤ leftCharge prev + 2*zeros xs + 2*extraGapCost xs+1 := by
  induction xs generalizing prev with
  | nil => simp [fulls,zeroHead,zeros,extraGapCost]
  | cons x xs ih =>
    have hx := hc x (by simp)
    have hh := localCharge d prev x xs hp hx h
    have hi := ih x hx (fun y hy => hc y (by simp [hy])) h.tail
    simp only [fulls,zeroHead,zeros,extraGapCost,List.map_cons,List.sum_cons,
      leftCharge,excess] at *
    omega

theorem full_count (d : ℕ) (xs : List Run)
    (hc : ∀ x∈xs, 1 ≤ x.afterCost) (h : NoInteriorFull d xs) :
    fulls d xs ≤ 2+2*zeros xs+2*extraGapCost xs := by
  let p : Run := ⟨0,1⟩
  have hh : NoInteriorFull d (p::xs) := by
    intro pre a b c tail he
    cases pre with
    | nil =>
      have ha : p=a := (List.cons.inj (by simpa using he)).1
      rw [← ha]
      simp [p]
    | cons y ys =>
      have htail : xs=ys++a::b::c::tail := (List.cons.inj (by simpa using he)).2
      exact h ys a b c tail htail
  have H := full_count_with_boundary d p xs (by decide) hc hh
  have hP : leftCharge p=1 := by decide
  rw [hP] at H
  omega

theorem mass_by_fulls (d : ℕ) (hd : 1 ≤ d) (xs : List Run)
    (hs : ∀ x∈xs, x.size ≤ d) :
    mass xs+(d-1)*zeros xs ≤ (d-1)*xs.length+fulls d xs := by
  induction xs with
  | nil => simp [mass,zeros,fulls]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have ht := ih (fun y hy => hs y (by simp [hy]))
    have hloc : x.size+(d-1)*Zero x ≤ d-1+Full d x := by
      simp only [Zero,Full]
      split_ifs <;> simp <;> omega
    simp only [mass,zeros,fulls,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem sharper_mass (d L : ℕ) (hd : 3 ≤ d) (xs : List Run)
    (hs : ∀ x∈xs, x.size ≤ d) (hc : ∀ x∈xs, 1 ≤ x.afterCost)
    (h : NoInteriorFull d xs)
    (hcost : (xs.map Run.afterCost).sum ≤ L+1) :
    mass xs ≤ (d-1)*(L+1)+2 := by
  have hf := full_count d xs hc h
  have hz := mass_by_fulls d (by omega) xs hs
  have hJ := extraGapCost_reserve xs hc
  have hzero := Nat.mul_le_mul_right (zeros xs) (show 2 ≤ d-1 by omega)
  have htax := Nat.mul_le_mul_right (extraGapCost xs) (show 2 ≤ d-1 by omega)
  have hlength : xs.length+extraGapCost xs ≤ L+1 := by omega
  have hscale := Nat.mul_le_mul_left (d-1) hlength
  rw [Nat.mul_add] at hscale
  omega

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.sharper_mass
