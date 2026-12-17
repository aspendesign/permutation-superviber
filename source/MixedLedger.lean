import MixedPack

namespace MixedStrips
namespace Packing

theorem length_emitAll (e : α) (w : α → ℕ) {bs : List (Block α)}
    (hv : Valid w bs) :
    (emitAll e bs).length + 1 = mass (bs.map (label w)) + bs.length := by
  induction bs with
  | nil => exact False.elim hv
  | cons a as ih =>
    cases as with
    | nil =>
      have hn : a.gap = none := hv
      simp [emitAll,emit,label,mass,hn]
    | cons b bs =>
      obtain ⟨⟨x,hx,_⟩,ht⟩ := hv
      have hp := ih ht
      change ((emit e a) ++ emitAll e (b::bs)).length + 1 = _
      simp only [List.length_append,List.length_cons,List.map_cons,mass,List.sum_cons] at *
      simp [emit,hx,label] at *
      omega

theorem triple_factor (e : α) {bs pre post : List (Block α)} {x y z : Block α}
    (he : bs = pre ++ x::y::z::post) {u v : α}
    (hu : x.gap = some u) (hv : y.gap = some v) :
    Factor (List.replicate x.size e ++ [u] ++ List.replicate y.size e ++ [v] ++
      List.replicate z.size e) (emitAll e bs) := by
  refine ⟨emitAll e pre,z.gap.toList ++ emitAll e post,?_⟩
  simp [he,emitAll,emit,hu,hv,List.append_assoc]

theorem right_factor (e : α) {bs pre post : List (Block α)} {x y : Block α}
    (he : bs = pre ++ x::y::post) {u : α} (hu : x.gap = some u) (hy : 1 ≤ y.size) :
    Factor (List.replicate x.size e ++ [u] ++ [e]) (emitAll e bs) := by
  refine ⟨emitAll e pre, List.replicate (y.size-1) e ++ y.gap.toList ++ emitAll e post,?_⟩
  have hrep : List.replicate y.size e = e :: List.replicate (y.size-1) e := by
    conv_lhs => rw [show y.size=y.size-1+1 by omega,List.replicate_succ]
  simp [he,emitAll,emit,hu,hrep,List.append_assoc]

theorem gap_mem (e : α) {bs : List (Block α)} (x : Block α) (hx : x∈bs)
    {u : α} (hu : x.gap = some u) : u ∈ emitAll e bs := by
  apply List.mem_flatMap.mpr
  exact ⟨x,hx,by simp [emit,hu]⟩

theorem noThree_blocks (d : ℕ) (hd : 1 ≤ d) (e a b : α) (w : α → ℕ)
    (bs : List (Block α)) (hvalid : Valid w bs)
    (hunit : ∀ x∈emitAll e bs, w x = 1 → x=a ∨ x=b)
    (hR : ¬ Factor (List.replicate d e ++ [b] ++ [e]) (emitAll e bs))
    (hL : ¬ Factor (List.replicate d e ++ [a] ++ List.replicate d e ++ [a] ++
      List.replicate d e) (emitAll e bs)) :
    NoThreeFull d (bs.map (label w)) := by
  intro pp X Y Z rr he hh
  obtain ⟨pre,tail,hhbs,_,htail⟩ := List.map_eq_append_iff.mp he
  obtain ⟨x, tail', e₁, hx, H₁⟩ := List.map_eq_cons_iff.mp htail
  obtain ⟨y, tail'', e₂, hy, H₂⟩ := List.map_eq_cons_iff.mp H₁
  obtain ⟨z, post, e₃, hz, H₃⟩ := List.map_eq_cons_iff.mp H₂
  have hstruct : bs = pre ++ x::y::z::post := by simp [hhbs,e₁,e₂,e₃]
  have hvalid' : Valid w (x::y::z::post) :=
    valid_drop (pre:=pre) (by simp) (by rw [← hstruct]; exact hvalid)
  obtain ⟨⟨u,hu,_⟩, ⟨v,hv,_⟩,_⟩ := hvalid'
  rw [← hx,← hy,← hz] at hh
  obtain ⟨xs,ux,ys,vx,zs⟩ := hh
  change x.size=d at xs
  change y.size=d at ys
  change z.size=d at zs
  have ux' : w u=1 := by simpa [label,hu] using ux
  have vx' : w v=1 := by simpa [label,hv] using vx
  have uA : u=a := by
    rcases hunit u (gap_mem e x (by simp [hstruct]) hu) ux' with ha|hb
    · exact ha
    · exfalso
      apply hR
      simpa [xs,hb] using right_factor e (show bs = pre ++ x::y::(z::post) from hstruct) hu (by omega : 1 ≤ y.size)
  have vA : v=a := by
    rcases hunit v (gap_mem e y (by simp [hstruct]) hv) vx' with ha|hb
    · exact ha
    · exfalso
      apply hR
      have he' : bs = (pre++[x]) ++ y::z::post := by simp [hstruct,List.append_assoc]
      simpa [ys,hb] using right_factor e he' hv (by omega : 1 ≤ z.size)
  exact hL (by simpa [xs,ys,zs,uA,vA] using triple_factor e hstruct hu hv)

theorem ledger {α : Type} (e a b : α) [DecidableEq α] (w : α → ℕ) (xs : List α)
    (d : ℕ) (hd : 1 ≤ d) (h0 : w e=0)
    (hpos : ∀ x∈xs, x ≠ e → 1 ≤ w x)
    (hunit : ∀ x∈xs, w x=1 → x=a ∨ x=b)
    (hE : ¬ Factor (List.replicate (d+1) e) xs)
    (hR : ¬ Factor (List.replicate d e ++ [b] ++ [e]) xs)
    (hL : ¬ Factor (List.replicate d e ++ [a] ++ List.replicate d e ++ [a] ++
      List.replicate d e) xs) :
    ∃ runs : List Run, ∃ U : ℕ,
      (∀ x∈runs, x.size ≤ d) ∧ (∀ x∈runs, 1 ≤ x.afterCost) ∧
      NoThreeFull d runs ∧
      (runs.map Run.afterCost).sum ≤ (xs.map w).sum + 1 ∧
      U ≤ (xs.map w).sum ∧ xs.length = U+mass runs := by
  let bs := blocks e xs
  let runs := bs.map (label w)
  have he : emitAll e bs = xs := emitAll_pack e xs
  have hv : Valid w bs := valid_blocks e w xs hpos
  have hh : ∀ r∈runs, 1 ≤ r.afterCost := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact valid_cost hv t ht
  have hp := noThree_blocks d hd e a b w bs hv
  rw [he] at hp
  have hsum := sum_cost_emit e w h0 bs hv
  rw [he] at hsum
  have hsum' : (runs.map Run.afterCost).sum = (xs.map w).sum+1 := by
    simpa only [runs,List.map_map,Function.comp_def] using hsum
  have hlen := length_emitAll e w hv
  rw [he] at hlen
  have hlen' : xs.length + 1 = mass runs + runs.length := by simpa [runs] using hlen
  have hne : 1 ≤ runs.length := by simp [runs,bs,blocks]
  have hcost := extraGapCost_reserve runs hh
  refine ⟨runs,runs.length-1,?_,hh,hp hunit hR hL,hsum'.le,by omega,by omega⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  by_contra hs
  have hloc := block_factor e t ht
  rw [he] at hloc
  exact hE (factor_replicate e (by simpa [label] using (show d+1 ≤ (label w t).size by omega)) hloc)

end Packing
end MixedStrips

#print axioms MixedStrips.Packing.ledger
