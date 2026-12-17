import MixedCoordinates

namespace MixedStrips.TwoSided
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open SuperpermutationLowerBound.PermutationVertex

set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

def shiftB (s : ℕ) (hs : 7 ≤ s) : Equiv.Perm (Fin (s+1)) :=
  (cellG s hs)⁻¹ * (cellG s hs)⁻¹ * (cellRho s hs)⁻¹ *
    cellG s hs * cellRho s hs * (cellG s hs)⁻¹

/-- Symbolic, using only the piecewise coordinate arithmetic. -/
theorem b_coordinate (s i : ℕ) (hs : 10 ≤ s) (hi : i<s+1) :
    cellGInverseValue s (cellGInverseValue s (cellRhoInverseValue s
      (cellGValue s (cellRhoValue s (cellGInverseValue s (cellYValue s i)))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4)
      (prefixRotateIndex (s+1) s (s-2) i)) := by
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨
      (6 ≤ i ∧ i+4 ≤ s) ∨ i+3=s ∨ i+2=s ∨ i+1=s ∨ i=s := by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h|h
  · have r1 : cellYValue s (i) = 3 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (3) = s-1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (s-1) = s := by
      unfold cellRhoValue
      norm_num <;> split_ifs <;> omega
    have r4 : cellGValue s (s) = 1 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (1) = 1 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (1) = s := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (s) = s-3 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = s-2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (s-2) = s-5 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-5) = s-3 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 4 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (4) = 2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (2) = 3 := by
      unfold cellRhoValue
      norm_num <;> omega
    have r4 : cellGValue s (3) = 6 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (6) = 5 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (5) = 1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (1) = s := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = s-1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (s-1) = s-1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-1) = s := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 5 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (5) = 1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (1) = 1 := by
      unfold cellRhoValue
      norm_num <;> split_ifs <;> omega
    have r4 : cellGValue s (1) = 5 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (5) = 4 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (4) = 2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (2) = s-2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = 0 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (0) = s-4 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-4) = s-2 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 6 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (6) = 3 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (3) = 4 := by
      unfold cellRhoValue
      norm_num <;> omega
    have r4 : cellGValue s (4) = 7 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (7) = 6 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (6) = 3 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (3) = s-1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = 1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (1) = s-3 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-3) = s-1 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 7 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (7) = 4 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (4) = 5 := by
      unfold cellRhoValue
      norm_num <;> omega
    have r4 : cellGValue s (5) = 8 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (8) = 7 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (7) = 4 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (4) = 2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = 2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (2) = s-2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-2) = 2 := by
      unfold cellUValue
      norm_num <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 8 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (8) = 5 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (5) = 6 := by
      unfold cellRhoValue
      norm_num <;> omega
    have r4 : cellGValue s (6) = 9 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (9) = 8 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (8) = 5 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (5) = 1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = 3 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (3) = 0 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (0) = 1 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = i+3 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (i+3) = i := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (i) = i+1 := by
      unfold cellRhoValue
      norm_num <;> split_ifs <;> omega
    have r4 : cellGValue s (i+1) = i+4 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (i+4) = i+3 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (i+3) = i := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (i) = i-3 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = i-2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (i-2) = i-5 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (i-5) = i-3 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = s := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (s) = s-3 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (s-3) = s-2 := by
      unfold cellRhoValue
      norm_num <;> split_ifs <;> omega
    have r4 : cellGValue s (s-2) = 2 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (2) = s := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (s) = s-3 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (s-3) = s-6 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = s-5 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (s-5) = s-8 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-8) = s-6 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 2 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (2) = s-2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (s-2) = s-1 := by
      unfold cellRhoValue
      norm_num <;> split_ifs <;> omega
    have r4 : cellGValue s (s-1) = 3 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (3) = 2 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (2) = s-2 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (s-2) = s-5 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = s-4 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (s-4) = s-7 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-7) = s-5 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 1 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (1) = s := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (s) = 2 := by
      unfold cellRhoValue
      norm_num <;> omega
    have r4 : cellGValue s (2) = 4 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (4) = 3 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (3) = s-1 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (s-1) = s-4 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = s-3 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (s-3) = s-6 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s-6) = s-4 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
  · have r1 : cellYValue s (i) = 0 := by
      unfold cellYValue
      norm_num <;> split_ifs <;> omega
    have r2 : cellGInverseValue s (0) = 0 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r3 : cellRhoValue s (0) = 0 := by
      unfold cellRhoValue
      norm_num <;> split_ifs <;> omega
    have r4 : cellGValue s (0) = 0 := by
      unfold cellGValue
      norm_num <;> split_ifs <;> omega
    have r5 : cellRhoInverseValue s (0) = 0 := by
      unfold cellRhoInverseValue
      norm_num <;> split_ifs <;> omega
    have r6 : cellGInverseValue s (0) = 0 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r7 : cellGInverseValue s (0) = 0 := by
      unfold cellGInverseValue
      norm_num <;> split_ifs <;> omega
    have r8 : prefixRotateIndex (s+1) s (s-2) i = s := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r9 : prefixRotateIndex (s+1) (s-1) (s-4) (s) = s := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> omega
    have r10 : cellUValue s (s) = 0 := by
      unfold cellUValue
      norm_num <;> split_ifs <;> omega
    rw [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]

theorem b_slots (v : ℕ) (hv : 3 ≤ v) (i : Fin (v+8)) :
    shiftB (v+7) (by omega) (index (v:=v) 0 0 i) =
      index (v:=v) (v+4) (v+5) i := by
  apply Fin.ext
  have hright : (index (v:=v) (v+4) (v+5) i).val =
      cellUValue (v+7) (prefixRotateIndex (v+8) (v+6) (v+3)
        (prefixRotateIndex (v+8) (v+7) (v+5) i.val)) := rfl
  rw [hright]
  simp only [shiftB, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, cellG_apply_val,
    cellG_symm_apply_val, cellRho_apply_val, cellRho_symm_apply_val,
    short_index_val, rotate_zero]
  simpa only [show v+7+1=v+8 by omega, show v+7-1=v+6 by omega,
    show v+7-4=v+3 by omega,show v+7-2=v+5 by omega] using
    b_coordinate (v+7) i.val (by omega) (by omega : i.val<v+7+1)

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.b_slots
