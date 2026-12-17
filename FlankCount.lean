import PaidInterface

/- Count alternating pieces using the two neighbours of a piece.
   All lengths are natural numbers here, including the endpoint allowance. -/
namespace Flank
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
set_option maxHeartbeats 800000

def Alt (b : ℕ) (x : List ℕ) := Alternate (b-1) b x ∨ Alternate b (b-1) x

theorem start3 {b : ℕ} {x : List ℕ} (hb : 1 ≤ b) (h : Alt b x)
    (hlen : 3 ≤ x.length) (he : x.head? = some (b-1)) :
    ∃ u, x = [b-1,b,b-1] ++ u := by
  match x with
  | a :: c :: d :: xs =>
    refine ⟨xs,?_⟩
    have ha : a = b-1 := by simpa using he
    rcases h with h|h
    · exact by simp [h.1,h.2.1,h.2.2.1]
    · have hh := h.1; omega
  | [] | [_] | [_,_] => simp at hlen

theorem end3 {b : ℕ} {x : List ℕ} (hb : 1 ≤ b) (h : Alt b x)
    (hlen : 3 ≤ x.length) (he : x.getLast? = some (b-1)) :
    ∃ u, x = u ++ [b-1,b,b-1] := by
  induction x with
  | nil => simp at hlen
  | cons a xs ih =>
    by_cases hl : 3 ≤ xs.length
    · have hh : Alt b xs := by
        rcases h with h | h
        · exact Or.inr h.2
        · exact Or.inl h.2
      have hend : xs.getLast? = some (b-1) := by
        cases xs with
        | nil => simp at hl
        | cons t ts => simpa using he
      obtain ⟨u,hu⟩ := ih hh hl hend
      exact ⟨a :: u, by simp [hu]⟩
    · have h2 : xs.length = 2 := by simp at hlen; omega
      obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp h2
      have hd : d = b-1 := by simpa using he
      refine ⟨[],?_⟩
      rcases h with h|h
      · simp [h.1,h.2.1,h.2.2.1]
      · have hh := h.2.2.1; omega

def Flanked (b R : ℕ) (ls : List ℕ) : Prop :=
  ∀ pre post r, r ≤ R → R ≤ r+2 →
    ls ≠ pre ++ [b-1,b,b-1] ++ piece b r ++ [b-1,b,b-1] ++ post

theorem middle_bound {b R : ℕ} (hb : 1 ≤ b) (hr : 6 ≤ R)
    {ls pre post : List ℕ} {gs : List (List ℕ)}
    (avoid : Flanked b R ls) (hf : ls = pre ++ gs.flatten ++ post)
    (hj : Joined b gs) (ha : ∀ x∈gs, Alt b x) (hu : ∀ x∈gs, x.length ≤ 2*R-1)
    (l r : List (List ℕ)) (x y z : List ℕ) (he : gs = l ++ x :: y :: z :: r)
    (hx : 3 ≤ x.length) (hz : 3 ≤ z.length) : y.length ≤ 2*R-7 := by
  have h1 := hj l (z::r) x y he
  have h2 := hj (l++[x]) r y z (by simp [he])
  obtain ⟨u,hx'⟩ := end3 hb (ha x (by simp [he])) hx h1.1
  obtain ⟨w,hz'⟩ := start3 hb (ha z (by simp [he])) hz h2.2
  have hya := ha y (by simp [he])
  have hlen := hu y (by simp [he])
  have hodd := joined_internal_odd hb hj (before:=l++[x]) (after:=z::r)
    (x:=y) (by simp [he]) (by simp) (by simp) hya
  by_contra hbad
  let t := y.length/2+1
  have hy : y = piece b t := by
    rcases hya with h|h
    · apply alternate_unique h (alternate_lengths _ _ _)
      rw [alternatingLengths_length]
      dsimp [t]
      omega
    · have hh := h1.2
      cases y with
      | nil => simp at hh
      | cons a as => simp at hh; have := h.1; omega
  apply avoid (pre ++ l.flatten ++ u) (w ++ r.flatten ++ post) t
    (by dsimp [t]; omega) (by dsimp [t]; omega)
  rw [hf,he,hx',hz',hy]
  simp [List.append_assoc]

/-- A short piece provides a credit to each neighbour. -/
def credit (K : ℕ) (x : List ℕ) : ℕ := if x.length < 3 then K else 0

theorem segment_sum (D K : ℕ) (xs : List (List ℕ))
    (hi : ∀ x∈xs, x.length + 2*credit K x ≤ D + K)
    (hc : ∀ l r x y z, xs = l ++ x :: y :: z :: r →
       y.length + 2*credit K y ≤ D + credit K x + credit K z) :
    xs.flatten.length ≤ D*xs.length + 2*K := by
  have step (x y : List ℕ) (zs : List (List ℕ))
      (he : ∃ pre, xs = pre ++ x :: y :: zs) :
      (y::zs).flatten.length + credit K y ≤ D*(y::zs).length + credit K x + K := by
    induction zs generalizing x y with
    | nil =>
      obtain ⟨pre,hp⟩ := he
      have h := hi y (by simp [hp])
      simp
      omega
    | cons z zs ih =>
      obtain ⟨pre,hp⟩ := he
      have h := hc pre zs x y z hp
      have ht := ih y z ⟨pre++[x],by simp [hp]⟩
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  match xs with
  | [] => simp
  | [x] =>
    have h := hi x (by simp)
    simp
    omega
  | x::y::zs =>
    have h := hi x (by simp)
    have ht := step x y zs ⟨[],rfl⟩
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem group_sum {b R D K : ℕ} (hb : 1 ≤ b) (hr : 6 ≤ R)
    (hD : 2+2*K ≤ D) (hlo : 2*R-7 ≤ D) (hhi : 2*R-1 ≤ D+K)
    {ls pre post : List ℕ} {gs : List (List ℕ)}
    (avoid : Flanked b R ls) (hf : ls = pre ++ gs.flatten ++ post)
    (hj : Joined b gs) (ha : ∀ x∈gs, Alt b x) (hu : ∀ x∈gs, x.length ≤ 2*R-1) :
    gs.flatten.length ≤ D * gs.length + 2*K := by
  apply segment_sum
  · intro x hx
    have := hu x hx
    unfold credit
    split <;> omega
  · intro l r x y z he
    have hh := hu y (by simp [he])
    have hm := middle_bound hb hr avoid hf hj ha hu l r x y z he
    unfold credit
    split_ifs <;> omega
end Flank
