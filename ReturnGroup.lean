import ReturnCore
namespace Descent
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif Flank
set_option maxHeartbeats 1800000

theorem budget (R : ℕ) (hR : 12 ≤ R) {w : ℚ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    16 ≤ rate R w ∧ 0 ≤ extra w ∧ extra w + 1 ≤ rate R w := by
  have h : (17:ℚ) ≤ ((2*R-7:ℕ):ℚ) := by exact_mod_cast (show 17≤2*R-7 by omega)
  unfold rate extra
  constructor
  · linarith
  constructor <;> linarith

private theorem core_fit {b R : ℕ} (hb : 1 ≤ b) (hr : 12 ≤ R)
    {ls pre post : List ℕ} {gs : List (List ℕ)}
    (avoid : Flanked b R ls) (hf : ls = pre ++ gs.flatten ++ post)
    (hj : Joined b gs) (ha : ∀ x∈gs, Alt b x) (hu : ∀ x∈gs, x.length ≤ 2*R-1)
    (hlong : ∀ x∈gs, 3 ≤ x.length)
    (l r : List (List ℕ)) (x y z : List ℕ) (he : gs = l ++ x :: y :: z :: r) :
    Fits b R y := by
  have h1 := hj l (z::r) x y he
  have hya := ha y (by simp [he])
  have hlen := middle_bound hb (by omega) avoid hf hj ha hu l r x y z he
    (hlong _ (by simp [he])) (hlong _ (by simp [he]))
  have hodd := joined_internal_odd hb hj (before:=l++[x]) (after:=z::r)
    (x:=y) (by simp [he]) (by simp) (by simp) hya
  refine ⟨y.length/2+1, by omega, by omega, ?_⟩
  rcases hya with h|h
  · apply alternate_unique h (alternate_lengths _ _ _)
    rw [alternatingLengths_length]
    omega
  · have hh := h1.2
    cases y with
    | nil => simp at hh
    | cons a as => simp at hh; have := h.1; omega

theorem group_bound {b R : ℕ} (hb : 1 ≤ b) (hr : 12 ≤ R)
    {w : ℚ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    {ls pre post : List ℕ} {gs : List (List ℕ)}
    (avoid : Flanked b R ls) (core : Core b R w ls)
    (hf : ls = pre ++ gs.flatten ++ post) (hp : post ≠ [])
    (hj : Joined b gs) (ha : ∀ x∈gs, Alt b x) (hu : ∀ x∈gs, x.length ≤ 2*R-1) :
    (gs.flatten.length:ℚ) ≤ rate R w * gs.length + extra w := by
  obtain ⟨hc,he,hbgt⟩ := budget R hr hw hw'
  have hmax (x : List ℕ) (hx : x∈gs) : (x.length:ℚ) ≤ rate R w + 6 + w := by
    have h : (x.length:ℚ) ≤ ((2*R-7:ℕ):ℚ) + 6 := by
      exact_mod_cast (show x.length ≤ 2*R-7+6 by have := hu x hx; omega)
    unfold rate
    linarith
  by_cases hlong : ∀ x∈gs, 3 ≤ x.length
  · cases gs with
    | nil => simpa
    | cons a rest =>
      have h1 := hmax a (by simp)
      by_cases hn : rest = []
      · subst rest
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,
          List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
        unfold extra; linarith
      let z := rest.getLast hn
      let mid := rest.dropLast
      have heq : a :: rest = [a] ++ mid ++ [z] := by
        simpa [mid,z] using congrArg (List.cons a) (List.dropLast_append_getLast hn).symm
      have h2 := hmax z (by rw [heq]; simp)
      have hfit : ∀ x∈mid, Fits b R x := by
        intro x hx
        obtain ⟨l,r,he'⟩ := List.mem_iff_append.mp hx
        have hl : [a]++l ≠ [] := by simp
        have hh : r++[z] ≠ [] := by simp
        have hleft := List.dropLast_append_getLast hl
        obtain ⟨y,ys,hy⟩ := List.exists_cons_of_ne_nil hh
        apply core_fit hb hr avoid hf hj ha hu hlong ([a]++l).dropLast ys
          (([a]++l).getLast hl) x y
        rw [heq,he']
        calc
          _ = ([a]++l) ++ [x] ++ (r++[z]) := by simp [List.append_assoc]
          _ = _ := by
            rw [hy]
            conv_lhs => lhs; lhs; rw [← hleft]
            simp only [List.append_assoc,List.cons_append,List.nil_append]
      have hm := core (pre++a) (z++post) mid
        (by simp [hf,heq,List.append_assoc]) (by simp [hp]) hfit
      rw [heq]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_nil,Nat.cast_add,Nat.cast_one,
        Nat.cast_zero]
      unfold extra; linarith
  · push Not at hlong
    obtain ⟨x,hx,hs⟩ := hlong
    obtain ⟨l,r,hsplit⟩ := List.mem_iff_append.mp hx
    have hl := group_bound (gs:=l) hb hr hw hw' avoid core
      (pre:=pre) (post:=x++r.flatten++post) (by simp [hf,hsplit,List.append_assoc])
      (by simp [hp]) (by
        intro u v y z h
        exact hj u (v++x::r) y z (by simp [hsplit,h,List.append_assoc]))
      (fun y hy => ha y (by simp [hsplit,hy])) (fun y hy => hu y (by simp [hsplit,hy]))
    have hh := group_bound (gs:=r) hb hr hw hw' avoid core
      (pre:=pre++l.flatten++x) (post:=post) (by simp [hf,hsplit,List.append_assoc])
      hp (by
        intro u v y z h
        exact hj (l++[x]++u) v y z (by simp [hsplit,h,List.append_assoc]))
      (fun y hy => ha y (by simp [hsplit,hy])) (fun y hy => hu y (by simp [hsplit,hy]))
    have hs' : (x.length:ℚ) ≤ 2 := by exact_mod_cast (show x.length≤2 by omega)
    rw [hsplit]
    simp only [List.flatten_append,List.flatten_cons,List.length_append,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    by_cases hleft : l = []
    · rw [hleft]; simp only [List.flatten_nil,List.length_nil,Nat.cast_zero]; linarith
    by_cases hright : r = []
    · rw [hright]; simp only [List.flatten_nil,List.length_nil,Nat.cast_zero]; linarith
    have hodd := joined_internal_odd hb hj hsplit hleft hright (ha x hx)
    have hshort : (x.length:ℚ) ≤ 1 := by exact_mod_cast (show x.length≤1 by omega)
    linarith
termination_by gs.length
decreasing_by all_goals simp [hsplit]; all_goals omega

end Descent
#print axioms Descent.group_bound
