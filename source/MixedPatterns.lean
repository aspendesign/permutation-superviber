import MixedCoordinates
import pairs.ActualOne
import alternation.OneActualReturn

namespace MixedStrips
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open _root_.ChainReturns

def eff (b c : ℕ) := completedPair b c
def leftUnit (b c : ℕ) := completedPair (b-1) c
def rightUnit (b c : ℕ) := completedPair b (c-1)
def strip (b c R : ℕ) := repeatedCells (eff b c) (R-1)

def patternRight (b c R : ℕ) := strip b c R ++ rightUnit b c ++ eff b c
def patternLeft (b c R : ℕ) :=
  strip b c R ++ leftUnit b c ++ strip b c R ++ leftUnit b c ++ strip b c R

def beforeRight (b c R : ℕ) := strip b c R ++ rightUnit b c
def beforeLeft (b c R : ℕ) := strip b c R ++ leftUnit b c ++ strip b c R
def lateCell (b c R : ℕ) :=
  repeatedCells (eff b c) (R-2) ++ completedChain b ++ List.replicate (c-1) false

theorem repeat_snoc (w : List Bool) (k : ℕ) :
    repeatedCells w (k+1) = repeatedCells w k ++ w := by
  induction k with
  | zero => simp [repeatedCells]
  | succ k ih =>
    change w ++ repeatedCells w (k+1) = (w ++ repeatedCells w k) ++ w
    rw [ih, List.append_assoc]

theorem strip_last (b c R : ℕ) (hr : 2 ≤ R) :
    strip b c R = lateCell b c R ++ [true] := by
  unfold strip lateCell
  rw [show R-1=R-2+1 by omega, repeat_snoc]
  simp [eff,completedPair,completedChain,List.append_assoc]

theorem beforeRight_split (b c R : ℕ) (hr : 2 ≤ R) :
    ∃ t, beforeRight b c R = List.replicate (b-1) false ++ true :: t := by
  refine ⟨completedChain c ++ repeatedCells (eff b c) (R-2) ++ rightUnit b c,?_⟩
  unfold beforeRight strip
  rw [show R-1=R-2+1 by omega]
  simp [repeatedCells,eff,completedPair,completedChain,List.append_assoc]

theorem pair_starts_false {b c : ℕ} (hb : 2 ≤ b) :
    ∃ t, completedPair b c = false :: t := by
  refine ⟨List.replicate (b-2) false ++ [true] ++ completedChain c,?_⟩
  unfold completedPair completedChain at *
  rw [show b-1=b-2+1 by omega,List.replicate_succ]
  simp [List.append_assoc]

theorem norm_unit_right {F : Type} [Group F] (G H : F)
    (b c : ℕ) (hc : 1 ≤ c) :
    H*G^(c-1)*H*G^b = (H*G⁻¹*H⁻¹)*(H*G^c*H*G^b) := by
  conv_rhs => rw [show c=c-1+1 by omega,pow_succ']
  group

theorem norm_unit_left {F : Type} [Group F] (G H : F)
    (b c : ℕ) (hb : 1 ≤ b) :
    H*G^c*H*G^(b-1) = (H*G^c*H*G^b)*G⁻¹ := by
  conv_rhs => rw [show b=b-1+1 by omega,pow_succ]
  group

theorem phase_prev {F : Type} [Group F] (g : F) (b : ℕ) (hb : 1 ≤ b)
    (h : g^b=g⁻¹) : (g^(b-1))⁻¹ = g^2 := by
  symm
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_add,show 2+(b-1)=b+1 by omega,pow_succ,h]
  simp

theorem order_pred {F : Type} [Group F] (f : F) (R : ℕ) (hR : 1 ≤ R)
    (h : f^R=1) : f^(R-1)=f⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_succ,Nat.sub_add_cancel hR,h]

section SlotNorm

variable (v b c R : ℕ)

local notation "G" => cellG (v+7) (by omega)
local notation "H" => cellRho (v+7) (by omega)
local notation "N" => cellNormalization (v+7) (by omega)

theorem norm_strip (hb : 1 ≤ b) (hc : 1 ≤ c) (hr : 1 ≤ R)
    (horder : (H*G^c*H*G^b)^R=1) :
    N (strip b c R) = (H*G^c*H*G^b)⁻¹ := by
  simp only [strip,eff,repeatedCells_normalization,
      completedPair_normalization (v+7) (by omega) b c hb hc]
  exact order_pred _ R hr horder

theorem inverse_beforeRight (hb : 1 ≤ b) (hc : 2 ≤ c) (hr : 1 ≤ R)
    (horder : (H*G^c*H*G^b)^R=1) :
    (N (beforeRight b c R))⁻¹ = H*G*H⁻¹ := by
  simp only [beforeRight,cellNormalization_append,rightUnit,
    completedPair_normalization (v+7) (by omega) b (c-1) hb (by omega)]
  rw [norm_strip v b c R hb (by omega) hr horder,
    norm_unit_right G H b c (by omega)]
  group

theorem inverse_beforeLeft (hb : 2 ≤ b) (hc : 1 ≤ c) (hr : 1 ≤ R)
    (horder : (H*G^c*H*G^b)^R=1) :
    (N (beforeLeft b c R))⁻¹ = (H*G^c*H*G^b)*G := by
  simp only [beforeLeft,cellNormalization_append,leftUnit,
    completedPair_normalization (v+7) (by omega) (b-1) c (by omega) hc]
  rw [norm_strip v b c R (by omega) hc hr horder,
    norm_unit_left G H b c (by omega)]
  group

theorem inverse_late (hb : 1 ≤ b) (hc : 1 ≤ c) (hr : 2 ≤ R)
    (horder : (H*G^c*H*G^b)^R=1) :
    (N (lateCell b c R))⁻¹ = (H*G^c*H*G^b)*(H*G) := by
  have he := congrArg N (strip_last b c R hr)
  rw [norm_strip v b c R hb hc (by omega) horder,cellNormalization_append,
    cellNormalization_singleton_true] at he
  calc
    _ = ((H*G) * N (lateCell b c R))⁻¹ * (H*G) := by group
    _ = _ := by rw [← he, inv_inv]

theorem actual_right (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 2 ≤ R)
    (hpred : G^b=G⁻¹) (horder : (H*G^c*H*G^b)^R=1)
    {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (patternRight b c R) seg.deficitString := by
  obtain ⟨t,ht⟩ := beforeRight_split b c R hr
  obtain ⟨u,hu⟩ := pair_starts_false (b:=b) (c:=c) hb
  have hp₁ : patternRight b c R =
      List.replicate (b-1) false ++ true :: (t ++ eff b c) := by
    simpa [patternRight,beforeRight,List.append_assoc] using
      congrArg (fun w => w ++ eff b c) ht
  have hp₂ : patternRight b c R = beforeRight b c R ++ false :: u := by
    change beforeRight b c R ++ eff b c = _
    rw [eff,hu]
  apply exclusion seg _ _ _ _ _ _ _ hp₁ hp₂ 0 1 (v+7-4) 0
    (by simp) (by simp) (by simp <;> omega) (by simp <;> omega)
  · rw [ht,cellWord_append]
    simp
  · intro i
    change ((N (List.replicate (b-1) false))⁻¹) (index 0 (v+7-4) i) =
      ((N (beforeRight b c R))⁻¹) (index 1 0 i)
    rw [cellNormalization_replicate_false,phase_prev G b (by omega) hpred,
      inverse_beforeRight v b c R (by omega) hc (by omega) horder,
      ← turn_short_to_full]
    have h : G^2 * turn (v+7) (by omega) = H*G*H⁻¹ := by
      unfold turn transfer
      group
    simpa only [Equiv.Perm.mul_apply] using
      congrArg (fun f : Equiv.Perm (Fin (v+8)) => f (index 1 0 i)) h

theorem actual_left (hb : 3 ≤ b) (hc : 1 ≤ c) (hr : 2 ≤ R)
    (horder : (H*G^c*H*G^b)^R=1)
    {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (patternLeft b c R) seg.deficitString := by
  obtain ⟨u,hu⟩ := pair_starts_false (b:=b-1) (c:=c) (by omega)
  have hp₁ : patternLeft b c R =
      lateCell b c R ++ true :: (leftUnit b c ++ strip b c R ++ leftUnit b c ++ strip b c R) := by
    simp only [patternLeft,List.append_assoc]
    calc
      _ = (lateCell b c R ++ [true]) ++ (leftUnit b c ++ strip b c R ++ leftUnit b c ++ strip b c R) := by
        simpa only [List.append_assoc] using congrArg (fun x => x ++ (leftUnit b c ++ (strip b c R ++ (leftUnit b c ++ strip b c R)))) (strip_last b c R hr)
      _ = _ := by simp [List.append_assoc]
  have hp₂ : patternLeft b c R =
      beforeLeft b c R ++ false :: (u ++ strip b c R) := by
    simp [patternLeft,beforeLeft,leftUnit,hu,List.append_assoc]
  apply exclusion seg _ _ _ _ _ _ _ hp₁ hp₂ 0 1 0 2
    (by simp) (by simp) (by simp <;> omega) (by simp <;> omega)
  · unfold beforeLeft
    have he : strip b c R ++ leftUnit b c ++ strip b c R =
        (lateCell b c R ++ [true]) ++ (leftUnit b c ++ strip b c R) := by
      rw [List.append_assoc]; exact congrArg (fun x => x ++ (leftUnit b c ++ strip b c R)) (strip_last b c R hr)
    rw [he,cellWord_append,cellWord_append]
    simp
  · intro i
    change ((N (lateCell b c R))⁻¹) (index 0 0 i) =
      ((N (beforeLeft b c R))⁻¹) (index 1 2 i)
    rw [inverse_late v b c R (by omega) hc hr horder,
      inverse_beforeLeft v b c R (by omega) hc (by omega) horder,
      ← transfer_short_to_full]
    have h : ((H*G^c*H*G^b)*G) * transfer (v+7) (by omega) =
        (H*G^c*H*G^b)*(H*G) := by
      unfold transfer
      group
    simpa only [Equiv.Perm.mul_apply] using
      (congrArg (fun f : Equiv.Perm (Fin (v+8)) => f (index 0 0 i)) h).symm

end SlotNorm
end MixedStrips
#print axioms MixedStrips.actual_right
#print axioms MixedStrips.actual_left
