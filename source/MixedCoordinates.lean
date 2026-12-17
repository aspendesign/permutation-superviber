import SlotGeometry

namespace MixedStrips
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open SuperpermutationLowerBound.PermutationVertex

set_option maxHeartbeats 4000000

def transfer (s : ℕ) (hs : 7 ≤ s) : Equiv.Perm (Fin (s+1)) :=
  (cellG s hs)⁻¹ * cellRho s hs * cellG s hs

def transferValue (s i : ℕ) : ℕ :=
  if i=0 then 0 else if i=1 then 3 else if i=2 then 1
  else if i+1<s then i+1 else if i+1=s then 2 else s

theorem transfer_val (s : ℕ) (hs : 7 ≤ s) (i : Fin (s+1)) :
    (transfer s hs i).val = transferValue s i.val := by
  have hi := i.isLt
  simp only [transfer,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,
    cellG_symm_apply_val,cellG_apply_val,cellRho_apply_val]
  have hcases : (i.val=0) ∨ (i.val=1) ∨ (i.val=2) ∨ (3 ≤ i.val ∧ i.val+5 ≤ s) ∨ (i.val+4=s) ∨ (i.val+3=s) ∨ (i.val+2=s) ∨ (i.val+1=s) ∨ (i.val=s) := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h
  · have v0 : cellGValue s (i.val) = 0 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (0) = 0 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (0) = 0 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : transferValue s i.val = 0 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = 5 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (5) = 6 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (6) = 3 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : transferValue s i.val = 3 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = 4 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (4) = 5 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (5) = 1 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : transferValue s i.val = 1 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = i.val+3 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (i.val+3) = i.val+4 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (i.val+4) = i.val+1 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : transferValue s i.val = i.val+1 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = s-1 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (s-1) = s := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (s) = s-3 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : transferValue s i.val = i.val+1 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = s := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (s) = 2 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (2) = s-2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have ref : transferValue s i.val = i.val+1 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = 2 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (2) = 3 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (3) = s-1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have ref : transferValue s i.val = i.val+1 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = 3 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (3) = 4 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (4) = 2 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : transferValue s i.val = 2 := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellGValue s (i.val) = 1 := by
      unfold cellGValue
      split_ifs <;> omega
    have v1 : cellRhoValue s (1) = 1 := by
      unfold cellRhoValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (1) = s := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have ref : transferValue s i.val = s := by
      unfold transferValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega

def turn (s : ℕ) (hs : 7 ≤ s) : Equiv.Perm (Fin (s+1)) :=
  (cellG s hs)⁻¹ * transfer s hs * (cellRho s hs)⁻¹

def turnValue (s i : ℕ) : ℕ :=
  if i=0 then 0 else if i=1 then s-1 else if i=2 then s-3
  else if i=3 then s else if i=4 then 2 else if i=5 then 1
  else if i<s then i-3 else s-2

theorem turn_val (s : ℕ) (hs : 7 ≤ s) (i : Fin (s+1)) :
    (turn s hs i).val = turnValue s i.val := by
  have hi := i.isLt
  simp only [turn,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,
    cellG_symm_apply_val,transfer_val,cellRho_symm_apply_val]
  have hcases : (i.val=0) ∨ (i.val=1) ∨ (i.val=2) ∨ (i.val=3) ∨ (i.val=4) ∨ (i.val=5) ∨ (6 ≤ i.val ∧ i.val<s) ∨ (i.val=s) := by omega
  rcases hcases with h|h|h|h|h|h|h|h
  · have v0 : cellRhoInverseValue s (i.val) = 0 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (0) = 0 := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (0) = 0 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : turnValue s i.val = 0 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = 1 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (1) = 3 := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (3) = s-1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have ref : turnValue s i.val = s-1 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = s := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (s) = s := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (s) = s-3 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : turnValue s i.val = s-3 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = 2 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (2) = 1 := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (1) = s := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have ref : turnValue s i.val = s := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = 3 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (3) = 4 := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (4) = 2 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : turnValue s i.val = 2 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = 4 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (4) = 5 := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (5) = 1 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : turnValue s i.val = 1 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = i.val-1 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (i.val-1) = i.val := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (i.val) = i.val-3 := by
      unfold cellGInverseValue
      split_ifs <;> omega
    have ref : turnValue s i.val = i.val-3 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega
  · have v0 : cellRhoInverseValue s (i.val) = s-1 := by
      unfold cellRhoInverseValue
      split_ifs <;> omega
    have v1 : transferValue s (s-1) = 2 := by
      unfold transferValue
      split_ifs <;> omega
    have v2 : cellGInverseValue s (2) = s-2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have ref : turnValue s i.val = s-2 := by
      unfold turnValue
      split_ifs <;> omega
    rw [v0, v1, v2, ref] <;> omega

theorem rotate_zero (length cut i : ℕ) :
    prefixRotateIndex length cut 0 i = i := by
  unfold prefixRotateIndex
  split_ifs with h
  · rw [Nat.zero_add, Nat.mod_eq_of_lt h]
  · rfl

theorem rotate_once (len s k i : ℕ) (hk : k<s) :
    prefixRotateIndex len s k i =
      if i<s then if i+k<s then i+k else i+k-s else i := by
  unfold prefixRotateIndex
  rw [Nat.add_comm k i]
  by_cases hi : i<s
  · by_cases h : i+k<s
    · simp [hi,h,Nat.mod_eq_of_lt h]
    · have hh : i+k-s < s := by omega
      have hs : s ≤ i+k := by omega
      simp only [hi,h,ite_true,ite_false]
      rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt hh]
  · simp [hi]

theorem short_index_val (v k : ℕ) (i : Fin (v+8)) :
    (index (v:=v) 0 k i).val =
      cellYValue (v+7) (prefixRotateIndex (v+8) (v+7) k i.val) := rfl

theorem full_index_val (v k : ℕ) (i : Fin (v+8)) :
    (index (v:=v) 1 k i).val =
      cellUValue (v+7) (prefixRotateIndex (v+8) (v+7) k i.val) := by
  change cellUValue (v+7) (prefixRotateIndex (v+8) (v+6) 0 _) = _
  rw [rotate_zero]
  rfl

theorem turn_identity_val (s i : ℕ) (hs : 7 ≤ s) (hi : i<s+1) :
    turnValue s (cellUValue s i) = cellYValue s (prefixRotateIndex (s+1) s (s-4) i) := by
  have hcases : (i=0) ∨ (i=1) ∨ (i=2) ∨ (i=3) ∨ (4 ≤ i ∧ i+3 ≤ s) ∨ (i+2=s) ∨ (i+1=s) ∨ (i=s) := by omega
  rcases hcases with h|h|h|h|h|h|h|h
  · have h1 : cellUValue s i = 1 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (1) = s-1 := by
      unfold turnValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s-4 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s-4) = s-1 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = 3 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (3) = s := by
      unfold turnValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s-3 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s-3) = s := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = 4 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (4) = 2 := by
      unfold turnValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s-2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s-2) = 2 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = 5 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (5) = 1 := by
      unfold turnValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s-1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s-1) = 1 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = i+2 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (i+2) = i-1 := by
      unfold turnValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have h3 : prefixRotateIndex (s+1) s (s-4) i = i-4 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (i-4) = i-1 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = 2 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (2) = s-3 := by
      unfold turnValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s-6 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s-6) = s-3 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = s := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (s) = s-2 := by
      unfold turnValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s-5 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s-5) = s-2 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellUValue s i = 0 := by
      unfold cellUValue
      split_ifs <;> omega
    have h2 : turnValue s (0) = 0 := by
      unfold turnValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (s-4) i = s := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellYValue s (s) = 0 := by
      unfold cellYValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega

theorem transfer_identity_val (s i : ℕ) (hs : 7 ≤ s) (hi : i<s+1) :
    transferValue s (cellYValue s i) = cellUValue s (prefixRotateIndex (s+1) s (2) i) := by
  have hcases : (i+5 ≤ s) ∨ (i+4=s) ∨ (i+3=s) ∨ (i+2=s) ∨ (i+1=s) ∨ (i=s) := by omega
  rcases hcases with h|h|h|h|h|h
  · have h1 : cellYValue s i = i+3 := by
      unfold cellYValue
      split_ifs <;> omega
    have h2 : transferValue s (i+3) = i+4 := by
      unfold transferValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (2) i = i+2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellUValue s (i+2) = i+4 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellYValue s i = s-1 := by
      unfold cellYValue
      split_ifs <;> omega
    have h2 : transferValue s (s-1) = 2 := by
      unfold transferValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (2) i = s-2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellUValue s (s-2) = 2 := by
      unfold cellUValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellYValue s i = s := by
      unfold cellYValue
      split_ifs <;> omega
    have h2 : transferValue s (s) = s := by
      unfold transferValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (2) i = s-1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellUValue s (s-1) = s := by
      unfold cellUValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellYValue s i = 2 := by
      unfold cellYValue
      split_ifs <;> omega
    have h2 : transferValue s (2) = 1 := by
      unfold transferValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (2) i = 0 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellUValue s (0) = 1 := by
      unfold cellUValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellYValue s i = 1 := by
      unfold cellYValue
      split_ifs <;> omega
    have h2 : transferValue s (1) = 3 := by
      unfold transferValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (2) i = 1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellUValue s (1) = 3 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> first | omega | (trace_state; omega)
    rw [h1,h2,h3,h4] <;> omega
  · have h1 : cellYValue s i = 0 := by
      unfold cellYValue
      split_ifs <;> omega
    have h2 : transferValue s (0) = 0 := by
      unfold transferValue
      split_ifs <;> omega
    have h3 : prefixRotateIndex (s+1) s (2) i = s := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have h4 : cellUValue s (s) = 0 := by
      unfold cellUValue
      split_ifs <;> omega
    rw [h1,h2,h3,h4] <;> omega


theorem turn_short_to_full (v : ℕ) (i : Fin (v+8)) :
    turn (v+7) (by omega) (index (v:=v) 1 0 i) = index (v:=v) 0 (v+7-4) i := by
  apply Fin.ext
  have hi := i.isLt
  rw [turn_val,full_index_val,short_index_val,rotate_zero]
  exact turn_identity_val (v+7) i.val (by omega) (by omega)

theorem transfer_short_to_full (v : ℕ) (i : Fin (v+8)) :
    transfer (v+7) (by omega) (index (v:=v) 0 0 i) = index (v:=v) 1 2 i := by
  apply Fin.ext
  have hi := i.isLt
  rw [transfer_val,short_index_val,full_index_val,rotate_zero]
  exact transfer_identity_val (v+7) i.val (by omega) (by omega)

end MixedStrips
#print axioms MixedStrips.turn_short_to_full
#print axioms MixedStrips.transfer_short_to_full
