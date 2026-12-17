import MixedPatterns
import TwoSidedSlots

namespace MixedStrips.TwoSided
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open _root_.ChainReturns

def patternAA (b c R : ℕ) := eff b c ++ leftUnit b c ++ strip b c R ++ leftUnit b c
def patternBA (b c R : ℕ) := rightUnit b c ++ strip b c R ++ leftUnit b c
def prefixAA (b c R : ℕ) := eff b c ++ leftUnit b c ++ strip b c R
def prefixBA (b c R : ℕ) := rightUnit b c ++ strip b c R
def lateE (b c : ℕ) := completedChain b ++ List.replicate (c-1) false

theorem eff_last (b c : ℕ) : eff b c = lateE b c ++ [true] := by
  simp [eff,lateE,completedPair,completedChain,List.append_assoc]

theorem b_head (b c : ℕ) (hb : 2 ≤ b) :
    rightUnit b c = List.replicate (b-2) false ++ false :: true :: completedChain (c-1) := by
  unfold rightUnit completedPair completedChain
  rw [show b-1=b-2+1 by omega,List.replicate_add]
  simp [List.append_assoc]

theorem replica_prev2 {F : Type} [Group F] (G : F) (b : ℕ) (hb : 2 ≤ b)
    (h : G^b = G⁻¹) : (G^(b-2))⁻¹ = G^3 := by
  symm
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_add,show 3+(b-2)=b+1 by omega,pow_succ,h]
  simp

section
variable (v b c R : ℕ)
local notation "G" => cellG (v+7) (by omega)
local notation "H" => cellRho (v+7) (by omega)
local notation "N" => cellNormalization (v+7) (by omega)
local notation "F" => H*G^c*H*G^b

theorem inv_lateE (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (N (lateE b c))⁻¹ = F⁻¹*(H*G) := by
  have he := congrArg N (eff_last b c)
  simp only [eff,completedPair_normalization (v+7) (by omega) b c hb hc,
    cellNormalization_append,cellNormalization_singleton_true] at he
  calc
    _ = ((H*G)*N (lateE b c))⁻¹*(H*G) := by group
    _ = _ := by rw [←he]

theorem inv_prefixAA (hb : 2 ≤ b) (hc : 1 ≤ c) (hR : 1 ≤ R)
    (horder : F^R=1) : (N (prefixAA b c R))⁻¹ = F⁻¹*G := by
  simp only [prefixAA,cellNormalization_append,eff,leftUnit,
    completedPair_normalization (v+7) (by omega) b c (by omega) hc,
    completedPair_normalization (v+7) (by omega) (b-1) c (by omega) hc]
  rw [norm_strip v b c R (by omega) hc hR horder,norm_unit_left G H b c (by omega)]
  group

theorem inv_prefixBA (hb : 1 ≤ b) (hc : 2 ≤ c) (hR : 1 ≤ R)
    (hpred : G^b=G⁻¹) (horder : F^R=1) :
    (N (prefixBA b c R))⁻¹ = G*H⁻¹*G*H*G⁻¹ := by
  simp only [prefixBA,cellNormalization_append,rightUnit,
    completedPair_normalization (v+7) (by omega) b (c-1) hb (by omega)]
  rw [norm_strip v b c R hb (by omega) hR horder]
  rw [show c=c-1+1 by omega,pow_succ',hpred]
  simp [show c-1+1-1=c-1 by omega]
  group

theorem actual_AA (hb : 3 ≤ b) (hc : 1 ≤ c) (hR : 1 ≤ R)
    (horder : F^R=1)
    {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (patternAA b c R) seg.deficitString := by
  obtain ⟨u,hu⟩ := pair_starts_false (b:=b-1) (c:=c) (by omega)
  have he₁ : patternAA b c R =
      lateE b c ++ true :: (leftUnit b c ++ strip b c R ++ leftUnit b c) := by
    rw [patternAA,eff_last b c]
    simp [List.append_assoc]
  have he₂ : patternAA b c R = prefixAA b c R ++ false :: u := by
    change prefixAA b c R ++ leftUnit b c = _
    rw [leftUnit,hu]
  apply exclusion seg _ _ _ _ _ _ _ he₁ he₂ 0 1 0 2
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  · have he : prefixAA b c R = (lateE b c ++ [true]) ++ (leftUnit b c ++ strip b c R) := by
      simp only [prefixAA,eff_last b c,List.append_assoc]
    rw [he,cellWord_append,cellWord_append]
    simp
  · intro i
    change ((N (lateE b c))⁻¹) (index 0 0 i) =
      ((N (prefixAA b c R))⁻¹) (index 1 2 i)
    rw [inv_lateE v b c (by omega) hc,inv_prefixAA v b c R (by omega) hc hR horder,
      ← transfer_short_to_full]
    have hmm : (F⁻¹*(H*G)) = (F⁻¹*G)*transfer (v+7) (by omega) := by
      unfold transfer
      group
    simpa only [Equiv.Perm.mul_apply] using
      congrArg (fun f : Equiv.Perm (Fin (v+8)) => f (index 0 0 i)) hmm

theorem actual_BA (hv : 3 ≤ v) (hb : 3 ≤ b) (hc : 2 ≤ c) (hR : 1 ≤ R)
    (hpred : G^b=G⁻¹) (horder : F^R=1)
    {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (patternBA b c R) seg.deficitString := by
  obtain ⟨u,hu⟩ := pair_starts_false (b:=b-1) (c:=c) (by omega)
  have he₁ : patternBA b c R =
      List.replicate (b-2) false ++ false :: (true :: (completedChain (c-1) ++
        (strip b c R ++ leftUnit b c))) := by
    rw [patternBA,b_head b c (by omega)]
    simp [List.append_assoc]
  have he₂ : patternBA b c R = prefixBA b c R ++ false :: u := by
    change prefixBA b c R ++ leftUnit b c = _
    rw [leftUnit,hu]
  apply exclusion seg _ _ _ _ _ _ _ he₁ he₂ (v+4) 0 (v+5) 0
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  · unfold prefixBA
    rw [b_head b c (by omega),cellWord_append,cellWord_append]
    simp [cellWord_cons,cellDigits,List.append_assoc]
  · intro i
    change ((N (List.replicate (b-2) false))⁻¹) (index (v+4) (v+5) i) =
      ((N (prefixBA b c R))⁻¹) (index 0 0 i)
    rw [cellNormalization_replicate_false,replica_prev2 G b (by omega) hpred,
      inv_prefixBA v b c R (by omega) hc hR hpred horder,← b_slots v hv]
    have h : G^3*shiftB (v+7) (by omega) = G*H⁻¹*G*H*G⁻¹ := by
      unfold shiftB
      group
    simpa only [Equiv.Perm.mul_apply] using
      congrArg (fun f : Equiv.Perm (Fin (v+8)) => f (index 0 0 i)) h

end
end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.actual_AA
#print axioms MixedStrips.TwoSided.actual_BA
