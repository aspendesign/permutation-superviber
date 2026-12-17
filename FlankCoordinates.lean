import MixedCoordinates

/- New coordinate proofs for two flanked alternating factors.
   Uses the coordinate maps and slot detector from the pinned Haruhi_problem project.
   Each arithmetic branch is proved by omega, with no external decision oracle. -/
namespace Flank
open SuperpermutationLowerBound.Refinement SuperpermutationLowerBound.Refinement.SlotDetector
open SuperpermutationLowerBound.PermutationVertex MixedStrips
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.unusedTactic false

def shift1 (s : ℕ) (hs : 7 ≤ s) : Equiv.Perm (Fin (s+1)) :=
  cellRho s hs * (cellG s hs)⁻¹ * cellRho s hs * (cellG s hs)⁻¹ * (cellRho s hs)⁻¹ * cellG s hs * cellG s hs * (cellRho s hs)⁻¹ * (cellG s hs)⁻¹ * cellRho s hs * (cellG s hs)⁻¹ * cellRho s hs * cellG s hs * cellG s hs

private theorem step1_0 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : (0 ≤ i ∧ i + 10 ≤ s)) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = i + 3 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (i + 3) = i + 6 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (i + 6) = i + 9 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (i + 9) = i + 10 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (i + 10) = i + 7 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (i + 7) = i + 8 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (i + 8) = i + 5 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (i + 5) = i + 4 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (i + 4) = i + 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (i + 7) = i + 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (i + 10) = i + 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (i + 9) = i + 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (i + 6) = i + 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (i + 7) = i + 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (i + 4) = i + 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = i + 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (i + 2) = i + 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (i + 3) = i + 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_1 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 9 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s - 6 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s - 6) = s - 3 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (s - 3) = s := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (s) = 2 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (2) = s - 2 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 2) = s - 1 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 1) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 4) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (2) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (s) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (s - 3) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (s - 2) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (s - 5) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 7) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s - 6) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_2 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 8 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s - 5 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s - 5) = s - 2 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (s - 2) = 2 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (2) = 3 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (3) = s - 1 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 1) = s := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 3) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (3) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (2) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (s - 2) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (s - 1) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (s - 4) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 6) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s - 5) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_3 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 7 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s - 4 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s - 4) = s - 1 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (s - 1) = 3 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (3) = 4 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (4) = 2 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (2) = 3 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (3) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 1) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (4) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (3) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (s - 1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (s) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (s - 3) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 5) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s - 4) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_4 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 6 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s - 3 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s - 3) = s := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (s) = 1 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (1) = 1 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (1) = s := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s) = 2 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (2) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 2) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (s) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (2) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (s - 2) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 4) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s - 3) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_5 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 5 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s - 2 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s - 2) = 2 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (2) = 4 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (4) = 5 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (5) = 1 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (1) = s := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (6) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (5) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (s) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 3) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_6 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 4 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s - 1 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s - 1) = 3 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (3) = 6 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (6) = 7 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (7) = 4 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (4) = 5 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (5) = 1 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (8) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (7) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (4) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (5) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 2) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (0) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_7 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 3 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = s := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (s) = 1 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (1) = 5 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (5) = 6 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (6) = 3 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (3) = 4 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (4) = 2 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (2) = s := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (5) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (4) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (2) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (3) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (s - 1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s - 1) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s - 1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_8 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 2 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = 2 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (2) = 4 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (4) = 7 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (7) = 8 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (8) = 5 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (5) = 6 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (6) = 3 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (3) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (7) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (6) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (3) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (4) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (2) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (0) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_9 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 1 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = 1 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (1) = 5 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (5) = 8 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (8) = 9 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (9) = 6 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (6) = 7 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (7) = 4 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (4) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (6) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (9) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (8) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (5) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (6) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (3) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (1) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  

private theorem step1_10 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 0 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
    have v0 : cellYValue s (i) = 0 := by
      unfold cellYValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : cellGValue s (0) = 0 := by
      clear v0
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellGValue s (0) = 0 := by
      clear v0 v1
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellRhoValue s (0) = 0 := by
      clear v0 v1 v2
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellRhoValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : prefixRotateIndex (s+1) s 2 (i) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : prefixRotateIndex (s+1) (s-1) 1 (s) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellUValue s (s) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]


theorem digits1 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) :
    cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellYValue s (i))))))))))))))) =
    cellUValue s (prefixRotateIndex (s+1) (s-1) 1 (prefixRotateIndex (s+1) s 2 (i))) := by
  have hc : (0 ≤ i ∧ i + 10 ≤ s) ∨ i + 9 = s ∨ i + 8 = s ∨ i + 7 = s ∨ i + 6 = s ∨ i + 5 = s ∨ i + 4 = s ∨ i + 3 = s ∨ i + 2 = s ∨ i + 1 = s ∨ i + 0 = s := by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h|h
  · exact step1_0 s i hs hi h
  · exact step1_1 s i hs hi h
  · exact step1_2 s i hs hi h
  · exact step1_3 s i hs hi h
  · exact step1_4 s i hs hi h
  · exact step1_5 s i hs hi h
  · exact step1_6 s i hs hi h
  · exact step1_7 s i hs hi h
  · exact step1_8 s i hs hi h
  · exact step1_9 s i hs hi h
  · exact step1_10 s i hs hi h

theorem slot1 (v : ℕ) (hv : 18 ≤ v+7) (i : Fin (v+8)) :
    shift1 (v+7) (by omega) (index (v:=v) 0 0 i) = index (v:=v) 2 2 i := by
  apply Fin.ext
  have hrow : (index (v:=v) 2 2 i).val =
      cellUValue (v+7) (prefixRotateIndex (v+8) (v+6) 1
        (prefixRotateIndex (v+8) (v+7) 2 i.val)) := rfl
  simp only [shift1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, cellG_apply_val,
    cellG_symm_apply_val, cellRho_apply_val, cellRho_symm_apply_val,
    hrow, short_index_val, rotate_zero]
  simpa only [show v+7+1=v+8 by omega, show v+7-1=v+6 by omega] using
    digits1 (v+7) i.val hv (by omega : i.val<v+7+1)

def shift2 (s : ℕ) (hs : 7 ≤ s) : Equiv.Perm (Fin (s+1)) :=
  cellRho s hs * (cellG s hs)⁻¹ * (cellRho s hs)⁻¹ * cellG s hs * cellG s hs * (cellRho s hs)⁻¹ * cellG s hs * (cellRho s hs)⁻¹ * cellG s hs * cellG s hs * (cellRho s hs)⁻¹ * (cellG s hs)⁻¹ * cellRho s hs * cellG s hs * cellG s hs

private theorem step2_0 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 0) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 10 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 10) = s - 13 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 13) = s - 11 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 11) = s - 8 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 8) = s - 5 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 5) = s - 4 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 4) = s - 7 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 7) = s - 8 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 8) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s - 2) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (s) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (6) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (5) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs; first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_1 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 1) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 9 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 9) = s - 12 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 12) = s - 10 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 10) = s - 7 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 7) = s - 4 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 4) = s - 3 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 3) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 6) = s - 7 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 7) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s - 1) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (2) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (5) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (4) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (2) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_2 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 2) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 8 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 8) = s - 11 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 11) = s - 9 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 9) = s - 6 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 6) = s - 3 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 3) = s - 2 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 2) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 5) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 6) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (3) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (7) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (6) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (3) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_3 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 3) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 7 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 7) = s - 10 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 10) = s - 8 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 8) = s - 5 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 2) = s - 1 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 1) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 4) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (2) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (8) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (7) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (4) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_4 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 4) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 6 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 6) = s - 9 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 9) = s - 7 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 7) = s - 4 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 1) = s := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 3) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (3) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (4) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (6) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (9) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (8) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (5) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_5 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 5) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 5 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 5) = s - 8 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 8) = s - 6 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 6) = s - 3 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s) = 2 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (2) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 2) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (5) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (7) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (10) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (9) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (6) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_6 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 6) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 4 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 4) = s - 7 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 7) = s - 5 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (2) = 3 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (3) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 1) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (4) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (6) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (8) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (11) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (10) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (7) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_7 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 7) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 3 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 3) = s - 6 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 6) = s - 4 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (3) = 4 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (4) = 2 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (2) = s := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (5) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (7) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (6) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (9) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (12) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (11) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (8) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_8 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 8) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 2) = s - 5 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 5) = s - 3 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (1) = s := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (6) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (8) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (7) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (10) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (13) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (12) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (9) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_9 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 9) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 1) = s - 1 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 1) = s := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s) = 1 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (5) = 6 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (6) = 3 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (3) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (7) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (6) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (9) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (8) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (11) = 14 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (14) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (13) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (10) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_10 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 10) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = 0 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (0) = s - 4 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 4) = s - 2 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (4) = 5 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (5) = 1 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (1) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (8) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (7) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (10) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (9) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (12) = 15 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (15) = 14 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (14) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (11) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_11 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 11) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = 1 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (1) = s - 3 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 3) = s - 1 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (6) = 7 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (7) = 4 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (4) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (3) = 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (6) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (9) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (8) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (11) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (10) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (13) = 16 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (16) = 15 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (15) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (12) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_12 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 12) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = 2 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (2) = s - 2 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 2) = 2 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (2) = 4 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (7) = 8 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (8) = 5 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (5) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (4) = 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (7) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (10) = 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (9) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (12) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (11) = 14 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (14) = 17 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (17) = 16 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (16) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (13) = 14 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 14 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_13 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i = 13) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = 3 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (3) = 0 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (0) = 1 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (1) = 5 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (8) = 9 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (9) = 6 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (6) = 5 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (5) = 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (8) = 11 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (11) = 10 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (10) = 13 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (13) = 12 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (12) = 15 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (15) = 18 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (18) = 17 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (17) = 14 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (14) = 15 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 15 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_14 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : (14 ≤ i ∧ i + 5 ≤ s)) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = i - 10 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (i - 10) = i - 13 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (i - 13) = i - 11 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (i - 11) = i - 8 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (i - 8) = i - 5 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (i - 5) = i - 4 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (i - 4) = i - 7 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (i - 7) = i - 8 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (i - 8) = i - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (i - 5) = i - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (i - 2) = i - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (i - 3) = i := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (i) = i - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (i - 1) = i + 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (i + 2) = i + 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (i + 5) = i + 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (i + 4) = i + 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (i + 1) = i + 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = i + 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_15 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 4 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 14 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 14) = s - 17 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 17) = s - 15 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 15) = s - 12 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 12) = s - 9 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 9) = s - 8 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 8) = s - 11 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 11) = s - 12 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 12) = s - 9 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 9) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s - 6) = s - 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 7) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (s - 4) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (2) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (s) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (s - 3) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_16 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 3 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 13 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 13) = s - 16 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 16) = s - 14 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 14) = s - 11 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 11) = s - 8 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 8) = s - 7 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 7) = s - 10 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 10) = s - 11 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 11) = s - 8 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 8) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s - 5) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 6) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (s - 3) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (s - 1) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (3) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (2) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (s - 2) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_17 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 2 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 12 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 12) = s - 15 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 15) = s - 13 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 13) = s - 10 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 10) = s - 7 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 7) = s - 6 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 6) = s - 9 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 9) = s - 10 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 10) = s - 7 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 7) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s - 4) = s - 5 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 5) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (s - 2) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (s - 3) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (s) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (1) = 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (s) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_18 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 1 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s - 11 := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s - 11) = s - 14 := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s - 14) = s - 12 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (s - 12) = s - 9 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (s - 9) = s - 6 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (s - 6) = s - 5 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (s - 5) = s - 8 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (s - 8) = s - 9 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (s - 9) = s - 6 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (s - 6) = s - 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (s - 3) = s - 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (s - 4) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (s - 1) = s - 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (s - 2) = 2 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (2) = 4 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (4) = 3 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (3) = s - 1 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (s - 1) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = s := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]
  

private theorem step2_19 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) (h : i + 0 = s) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
    have v0 : prefixRotateIndex (s+1) s (s-10) (i) = s := by
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v1 : prefixRotateIndex (s+1) (s-1) (s-4) (s) = s := by
      clear v0
      rw [rotate_once _ _ _ _ (by omega)]
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v2 : cellUValue s (s) = 0 := by
      clear v0 v1
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v3 : cellGValue s (0) = 0 := by
      clear v0 v1 v2
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v4 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v5 : cellRhoValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v6 : cellGInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v7 : cellRhoInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v8 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v9 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v10 : cellRhoInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v11 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v12 : cellRhoInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v13 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v14 : cellGValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
      unfold cellGValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v15 : cellRhoInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      unfold cellRhoInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v16 : cellGInverseValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      unfold cellGInverseValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v17 : cellRhoValue s (0) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
      unfold cellRhoValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    have v18 : cellUValue s (i) = 0 := by
      clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      unfold cellUValue
      split_ifs <;> first | exact False.elim (by assumption) | omega
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]


theorem digits2 (s i : ℕ) (hs : 18 ≤ s) (hi : i < s+1) :
    cellRhoValue s (cellGInverseValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellRhoInverseValue s (cellGValue s (cellGValue s (cellRhoInverseValue s (cellGInverseValue s (cellRhoValue s (cellGValue s (cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4) (prefixRotateIndex (s+1) s (s-10) (i)))))))))))))))))) =
    cellUValue s (i) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ (14 ≤ i ∧ i + 5 ≤ s) ∨ i + 4 = s ∨ i + 3 = s ∨ i + 2 = s ∨ i + 1 = s ∨ i + 0 = s := by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact step2_0 s i hs hi h
  · exact step2_1 s i hs hi h
  · exact step2_2 s i hs hi h
  · exact step2_3 s i hs hi h
  · exact step2_4 s i hs hi h
  · exact step2_5 s i hs hi h
  · exact step2_6 s i hs hi h
  · exact step2_7 s i hs hi h
  · exact step2_8 s i hs hi h
  · exact step2_9 s i hs hi h
  · exact step2_10 s i hs hi h
  · exact step2_11 s i hs hi h
  · exact step2_12 s i hs hi h
  · exact step2_13 s i hs hi h
  · exact step2_14 s i hs hi h
  · exact step2_15 s i hs hi h
  · exact step2_16 s i hs hi h
  · exact step2_17 s i hs hi h
  · exact step2_18 s i hs hi h
  · exact step2_19 s i hs hi h

theorem slot2 (v : ℕ) (hv : 18 ≤ v+7) (i : Fin (v+8)) :
    shift2 (v+7) (by omega) (index (v:=v) (v+4) (v+7-10) i) = index (v:=v) 1 0 i := by
  apply Fin.ext
  have hrow : (index (v:=v) (v+4) (v+7-10) i).val =
      cellUValue (v+7) (prefixRotateIndex (v+8) (v+6) (v+3)
        (prefixRotateIndex (v+8) (v+7) (v+7-10) i.val)) := rfl
  simp only [shift2, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, cellG_apply_val,
    cellG_symm_apply_val, cellRho_apply_val, cellRho_symm_apply_val,
    hrow, full_index_val, rotate_zero]
  simpa only [show v+7+1=v+8 by omega, show v+7-1=v+6 by omega, show v+7-4=v+3 by omega] using
    digits2 (v+7) i.val hv (by omega : i.val<v+7+1)

end Flank
