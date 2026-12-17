import MixedLedger
import TwoSidedRun

namespace MixedStrips.TwoSided
open Packing

theorem two_gap_factor (e : α) {bs pre post : List (Block α)} {x y : Block α}
    (he : bs = pre ++ x::y::post) {u v : α}
    (hu : x.gap=some u) (hv : y.gap=some v) :
    Factor ([u] ++ List.replicate y.size e ++ [v]) (emitAll e bs) := by
  refine ⟨emitAll e pre ++ List.replicate x.size e,emitAll e post,?_⟩
  simp [he,emitAll,emit,hu,hv,List.append_assoc]

theorem two_gap_with_left (e : α) {bs pre post : List (Block α)} {x y : Block α}
    (he : bs = pre ++ x::y::post) {u v : α}
    (hu : x.gap=some u) (hv : y.gap=some v) (hx : 1 ≤ x.size) :
    Factor ([e] ++ [u] ++ List.replicate y.size e ++ [v]) (emitAll e bs) := by
  refine ⟨emitAll e pre ++ List.replicate (x.size-1) e,emitAll e post,?_⟩
  have hx' : List.replicate x.size e = List.replicate (x.size-1) e ++ [e] := by
    have hh := List.replicate_add (m:=x.size-1) (n:=1) (a:=e)
    rw [Nat.sub_add_cancel hx] at hh
    simpa using hh
  simp [he,emitAll,emit,hu,hv,List.append_assoc,hx']

theorem noInterior_blocks (d : ℕ) (hd : 1 ≤ d) (e a b : α) (w : α → ℕ)
    (bs : List (Block α)) (hvalid : Valid w bs)
    (hunit : ∀ x∈emitAll e bs, w x=1 → x=a ∨ x=b)
    (hR : ¬ Factor (List.replicate d e ++ [b] ++ [e]) (emitAll e bs))
    (hAA : ¬ Factor ([e] ++ [a] ++ List.replicate d e ++ [a]) (emitAll e bs))
    (hBA : ¬ Factor ([b] ++ List.replicate d e ++ [a]) (emitAll e bs)) :
    NoInteriorFull d (bs.map (label w)) := by
  intro pp X Y Z rr he hh
  obtain ⟨pre,tail,hhbs,_,htail⟩ := List.map_eq_append_iff.mp he
  obtain ⟨x, tail', e₁, hx, H₁⟩ := List.map_eq_cons_iff.mp htail
  obtain ⟨y, tail'', e₂, hy, H₂⟩ := List.map_eq_cons_iff.mp H₁
  obtain ⟨z, post, e₃, hz, _⟩ := List.map_eq_cons_iff.mp H₂
  have hstruct : bs = pre ++ x::y::z::post := by simp [hhbs,e₁,e₂,e₃]
  have hvalid' : Valid w (x::y::z::post) :=
    valid_drop (pre:=pre) (by simp) (by rw [←hstruct]; exact hvalid)
  obtain ⟨⟨u,hu,_⟩, ⟨v,hv,_⟩,_⟩ := hvalid'
  rw [← hx,← hy,← hz] at hh
  obtain ⟨xs,ux,ys,vx,zs⟩ := hh
  change 0 < x.size at xs
  change y.size=d at ys
  change 0 < z.size at zs
  have ux' : w u=1 := by simpa [label,hu] using ux
  have vx' : w v=1 := by simpa [label,hv] using vx
  have vA : v=a := by
    rcases hunit v (gap_mem e y (by simp [hstruct]) hv) vx' with ha|hb
    · exact ha
    · exfalso
      apply hR
      have he' : bs = (pre++[x]) ++ y::z::post := by simp [hstruct,List.append_assoc]
      simpa [ys,hb] using right_factor e he' hv (by omega : 1 ≤ z.size)
  rcases hunit u (gap_mem e x (by simp [hstruct]) hu) ux' with ha|hb
  · exact hAA (by simpa [ys,ha,vA] using
      two_gap_with_left e (show bs = pre ++ x::y::(z::post) from hstruct) hu hv (by omega))
  · exact hBA (by simpa [ys,hb,vA] using
      two_gap_factor e (show bs = pre ++ x::y::(z::post) from hstruct) hu hv)

theorem new_ledger {α : Type} (e a b : α) [DecidableEq α] (w : α → ℕ) (xs : List α)
    (d : ℕ) (hd : 1 ≤ d) (h0 : w e=0)
    (hpos : ∀ x∈xs, x ≠ e → 1 ≤ w x)
    (hunit : ∀ x∈xs, w x=1 → x=a ∨ x=b)
    (hE : ¬ Factor (List.replicate (d+1) e) xs)
    (hR : ¬ Factor (List.replicate d e ++ [b] ++ [e]) xs)
    (hAA : ¬ Factor ([e] ++ [a] ++ List.replicate d e ++ [a]) xs)
    (hBA : ¬ Factor ([b] ++ List.replicate d e ++ [a]) xs) :
    ∃ runs : List Run, ∃ U : ℕ,
      (∀ x∈runs, x.size ≤ d) ∧ (∀ x∈runs, 1 ≤ x.afterCost) ∧
      NoInteriorFull d runs ∧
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
  have hp := noInterior_blocks d hd e a b w bs hv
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
  refine ⟨runs,runs.length-1,?_,hh,hp hunit hR hAA hBA,hsum'.le,by omega,by omega⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  by_contra hs
  have hloc := block_factor e t ht
  rw [he] at hloc
  exact hE (factor_replicate e (by simpa [label] using (show d+1 ≤ (label w t).size by omega)) hloc)

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.new_ledger
