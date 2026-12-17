import MixedRunAccount

namespace MixedStrips
namespace Packing

structure Block (α : Type) where
  size : ℕ
  gap : Option α

def emit (e : α) (b : Block α) : List α :=
  List.replicate b.size e ++ b.gap.toList

def emitAll (e : α) (bs : List (Block α)) : List α := bs.flatMap (emit e)

def label (w : α → ℕ) (b : Block α) : Run :=
  ⟨b.size, (b.gap.map w).getD 1⟩

def pack (e : α) [DecidableEq α] : List α → Block α × List (Block α)
  | [] => (⟨0, none⟩, [])
  | x::xs =>
    let (b, bs) := pack e xs
    if x = e then (⟨b.size+1,b.gap⟩, bs) else (⟨0,some x⟩,b::bs)

def blocks (e : α) [DecidableEq α] (xs : List α) : List (Block α) :=
  (pack e xs).1 :: (pack e xs).2

theorem emitAll_pack (e : α) [DecidableEq α] (xs : List α) :
    emitAll e (blocks e xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : pack e xs with
    | mk b bs =>
      simp only [blocks, h] at ih
      by_cases he : a=e
      · subst a
        simpa [blocks, pack, h, emitAll, emit, List.replicate_succ] using congrArg (e::·) ih
      · simpa [blocks, pack, h, he, emitAll, emit] using congrArg (a::·) ih

def Valid (w : α → ℕ) : List (Block α) → Prop
  | [] => False
  | [b] => b.gap = none
  | b::c::cs => (∃ a, b.gap = some a ∧ 1 ≤ w a) ∧ Valid w (c::cs)

theorem valid_blocks (e : α) [DecidableEq α] (w : α → ℕ) (xs : List α)
    (hpos : ∀ a∈xs, a ≠ e → 1 ≤ w a) : Valid w (blocks e xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hv := ih (fun x hx => hpos x (by simp [hx]))
    cases h : pack e xs with
    | mk b bs =>
      simp only [blocks, h] at hv
      by_cases he : a=e
      · cases bs <;> simpa [blocks,pack,h,he,Valid] using hv
      · simpa [blocks,pack,h,he,Valid] using
          And.intro (show ∃ x, some a = some x ∧ 1 ≤ w x from
            ⟨a,rfl,hpos a (by simp) he⟩) hv

theorem valid_drop {w : α → ℕ} {pre tail : List (Block α)}
    (ht : tail ≠ []) (h : Valid w (pre ++ tail)) : Valid w tail := by
  induction pre with
  | nil => exact h
  | cons b bs ih =>
    apply ih
    cases hm : bs ++ tail with
    | nil => simp [List.append_eq_nil_iff.mp hm |>.2] at ht
    | cons c cs =>
      simp only [List.cons_append, hm, Valid] at h
      simpa [hm] using h.2

theorem valid_cost {w : α → ℕ} {bs : List (Block α)} (hv : Valid w bs) :
    ∀ b∈bs, 1 ≤ (label w b).afterCost := by
  induction bs with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      have hn : a.gap = none := hv
      simp [label,hn]
    | cons c cs =>
      obtain ⟨⟨x,hx,hp⟩,ht⟩ := hv
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa [label,hx] using hp
      · exact ih ht b hb

theorem sum_cost_emit (e : α) (w : α → ℕ) (h0 : w e = 0)
    (bs : List (Block α)) (hv : Valid w bs) :
    ((bs.map (fun b => (label w b).afterCost)).sum) =
      ((emitAll e bs).map w).sum + 1 := by
  induction bs with
  | nil => exact False.elim hv
  | cons a as ih =>
    cases as with
    | nil =>
      have hn : a.gap = none := hv
      simp [emitAll,emit,label,hn,h0]
    | cons b bs =>
      obtain ⟨⟨x,hx,_⟩,ht⟩ := hv
      have hh := ih ht
      have he : emitAll e (a::b::bs) =
          (List.replicate a.size e ++ [x]) ++ emitAll e (b::bs) := by
        simp [emitAll,emit,hx]
      simp only [List.map_cons,List.sum_cons,he,List.map_append,List.sum_append,
        List.map_replicate,List.sum_replicate,h0,Nat.mul_zero,zero_add,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      simp [label,hx] at hh ⊢
      omega

def Factor (pat xs : List α) : Prop := ∃ pre post, xs = pre ++ pat ++ post

theorem factor_append_left {pat xs : List α} (pre : List α) (h : Factor pat xs) :
    Factor pat (pre ++ xs) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨pre++l,r,by simp [List.append_assoc]⟩

theorem block_factor (e : α) (b : Block α) {bs : List (Block α)} (hb : b∈bs) :
    Factor (List.replicate b.size e) (emitAll e bs) := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    change Factor _ (emit e c ++ emitAll e cs)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨[], b.gap.toList ++ emitAll e cs, by simp [emit,List.append_assoc]⟩
    · exact factor_append_left _ (ih hb)

theorem factor_replicate (e : α) {n k : ℕ} {xs : List α} (h : k ≤ n)
    (hf : Factor (List.replicate n e) xs) : Factor (List.replicate k e) xs := by
  obtain ⟨l,r,hr⟩ := hf
  refine ⟨l,List.replicate (n-k) e ++ r,?_⟩
  have hrep := List.replicate_add (a:=e) (m:=k) (n:=n-k)
  rw [Nat.add_sub_of_le h] at hrep
  rw [hr,hrep]
  simp only [List.append_assoc]

end Packing
end MixedStrips
