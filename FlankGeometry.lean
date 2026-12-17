import FlankCoordinates
import PaidInterface
import TightGeneral

/- The three new exclusions. We work with the reversed normalization convention
   of ReturnNormalization. A completed chain of length x acts as H G^x. -/
namespace Flank
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
open SuperpermutationLowerBound.Refinement.SlotDetector

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def triple (b : ℕ) := [b-1,b,b-1]
def Avoid (b R : ℕ) (ls : List ℕ) : Prop :=
  ∀ pre post r, r ≤ R → R ≤ r+2 →
    ls ≠ pre ++ triple b ++ piece b r ++ triple b ++ post

theorem win (j : ℕ) (xs : List ℕ) (hx : xs ≠ []) :
    chainWindow j 1 xs = (List.replicate j false ++ [true]) ++ completedChains xs ++ [false] := by
  rw [completedChains_eq xs hx]
  simp [chainWindow,hx,List.append_assoc]

theorem normal_piece (s b r : ℕ) (hs : 7 ≤ s) (hb : 2 ≤ b) :
    let G := cellG s hs
    let H := cellRho s hs
    cellNormalization s hs (cells b r) =
      (H * G^(b-1)) * ((H * G^b) * (H * G^(b-1)))^(r-1) := by
  have hc : cells b r =
      repeatedCells (completedPair (b-1) b) (r-1) ++ completedChain (b-1) := by
    unfold cells
    rw [completedChains_eq _ (piece_ne_nil _ _)]
    simp only [piece, chainCells_alternating,completedChain,List.append_assoc]
  dsimp only
  rw [hc,cellNormalization_append,completedChain_normalization _ hs _ (by omega),
    repeatedCells_normalization,completedPair_normalization _ hs _ _ (by omega) (by omega),
    mul_assoc (cellRho s hs * cellG s hs ^ b)]

theorem pred_power {F : Type} [Group F] (x : F) (R d : ℕ) (hd : d ≤ R) (h : x^R=1) :
    x^(R-d) = (x^d)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_add,Nat.sub_add_cancel hd,h]

theorem trigger {v : ℕ} {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (mid : List ℕ) (hm : mid ≠ [])
    (oi oj i j : ℕ) (hi : oi ≤ v+4) (hj : oj ≤ v+4)
    (si : i < if oi=0 then v+5 else v+7) (sj : j < if oj=0 then v+5 else v+7)
    (hit : ∀ k : Fin (v+8),
      norm (v:=v) ([false,true] ++ completedChains mid) (index oi i k) = index oj j k) :
    ¬ CellFactor (v+5) (chainWindow 1 1 mid) seg.deficitString := by
  rw [win _ _ hm]
  change ¬ CellFactor (v+5) (([false,true] ++ completedChains mid) ++ [false]) _
  apply exclusion seg _ [] ([false,true] ++ completedChains mid) false false
    (true :: (completedChains mid ++ [false])) [] (by simp) rfl oi oj i j hi hj si sj
  · rw [cellWord_append,List.length_append]
    have hlen : v+5 ≤ (cellWord (v+5) [false,true]).length := by
      simp [cellWord,cellDigits]
    simp only [cellWord_nil,List.length_nil]
    omega
  · intro k
    rw [← hit k,Equiv.symm_apply_apply]
    rfl

section
variable (v b R : ℕ)
local notation "G" => cellG (v+7) (by omega)
local notation "H" => cellRho (v+7) (by omega)
local notation "N" => cellNormalization (v+7) (by omega)
local notation "A" => (H * G^(b-1))
local notation "B" => (H * G^b)

theorem hit0 (hb : 3 ≤ b) (hr : 3 ≤ R) (hret : (B*A)^R = 1) :
    N (chainWindow (b-2) 1 (piece b R)) = 1 := by
  rw [win _ _ (piece_ne_nil b R)]
  change N (completedChain (b-1) ++ cells b R ++ [false]) = 1
  rw [cellNormalization_append,cellNormalization_append,normal_piece _ _ _ _ (by omega),
    completedChain_normalization _ _ _ (by omega),pred_power _ R 1 (by omega) hret,pow_one]
  have hA : A = B * G⁻¹ := by
    conv_rhs => lhs; rhs; rw [show b=b-1+1 by omega,pow_succ]
    group
  simp only [cellNormalization_cons,cellNormalization_nil,Bool.false_eq_true,ite_false,one_mul]
  change G * (A * (B * A)⁻¹ * A) = 1
  rw [hA]
  group

theorem hit1 (hb : 3 ≤ b) (hr : 3 ≤ R) (hret : (B*A)^R = 1) (hp : G^b=G⁻¹) :
    N ([false,true] ++ completedChains ([b,b-1] ++ piece b (R-1) ++ [b-1,b])) =
    shift1 (v+7) (by omega) := by
  have ha : G^(b-1) = G⁻¹*G⁻¹ := by
    calc
      _ = G^b*G⁻¹ := by
        conv_rhs => lhs; rw [show b=b-1+1 by omega,pow_succ]
        group
      _ = _ := by rw [hp]
  rw [completedChains_append,completedChains_append,completed_pair_chains,completed_pair_chains]
  rw [cellNormalization_append,cellNormalization_append,cellNormalization_append,
    completedPair_normalization _ _ _ _ (by omega) (by omega),
    completedPair_normalization _ _ _ _ (by omega) (by omega)]
  have he := normal_piece (v+7) b (R-1) (by omega) (by omega)
  dsimp only [cells] at he
  rw [he,show R-1-1=R-2 by omega,pred_power _ R 2 (by omega) hret]
  rw [cellNormalization_cons,cellNormalization_singleton_true,ha,hp]
  simp only [Bool.false_eq_true,ite_false,shift1,pow_two]
  group
  norm_num [pow_two, mul_assoc]

theorem hit2 (hb : 3 ≤ b) (hr : 3 ≤ R) (hret : (B*A)^R = 1) (hp : G^b=G⁻¹) :
    N ([false,true] ++ completedChains ([b-1] ++ piece b (R-2) ++ [b-1])) =
    shift2 (v+7) (by omega) := by
  have ha : G^(b-1) = G⁻¹*G⁻¹ := by
    calc
      _ = G^b*G⁻¹ := by
        conv_rhs => lhs; rw [show b=b-1+1 by omega,pow_succ]
        group
      _ = _ := by rw [hp]
  have hc : completedChains [b-1] = completedChain (b-1) := by simp [completedChains]
  rw [completedChains_append,completedChains_append,hc]
  rw [cellNormalization_append,cellNormalization_append,cellNormalization_append,
    completedChain_normalization _ _ _ (by omega)]
  have he := normal_piece (v+7) b (R-2) (by omega) (by omega)
  dsimp only [cells] at he
  rw [he,show R-2-1=R-3 by omega,pred_power _ R 3 (by omega) hret]
  rw [cellNormalization_cons,cellNormalization_singleton_true,ha,hp]
  simp only [Bool.false_eq_true,ite_false,shift2,pow_succ,pow_zero]
  group
  norm_num [pow_two, mul_assoc]
end

theorem avoidSlots (v b R : ℕ) (hv : 18 ≤ v+7) (hb : 3 ≤ b) (hR : 3 ≤ R)
    (hg : cellG (v+7) (by omega)^b = (cellG (v+7) (by omega))⁻¹)
    (hret : ((cellRho (v+7) (by omega) * cellG (v+7) (by omega)^b) *
       (cellRho (v+7) (by omega) * cellG (v+7) (by omega)^(b-1)))^R = 1)
    {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (v+5) ls seg.deficitString) : Avoid b R ls := by
  intro pre post r hr hr' he
  rcases (show r = R ∨ r = R-1 ∨ r = R-2 by omega) with h | h | h
  · subst r
    have eq : ls = (pre ++ [b-1,b]) ++ ((b-1) :: (piece b R ++ [b-1])) ++ ([b,b-1] ++ post) := by
      simp [he,triple,List.append_assoc]
    have hf := H _ (chainWindow_factor_of_list (r:=b-2) (s:=1) eq (by omega) (by omega))
    exact actual_identity_cell_avoidance (v+7) (by omega) p hp seg _
      (by simp [win _ _ (piece_ne_nil _ _)]) (hit0 v b R hb hR hret) hf
  · subst r
    let mid := [b,b-1] ++ piece b (R-1) ++ [b-1,b]
    have eq : ls = pre ++ ((b-1) :: (mid ++ [b-1])) ++ post := by
      simp [he,triple,mid,List.append_assoc]
    have hf := H _ (chainWindow_factor_of_list (r:=1) (s:=1) eq (by omega) (by omega))
    apply trigger seg mid (by simp [mid]) 0 2 0 2 (by omega) (by omega)
      (by simp) (by simp) _ hf
    intro k
    unfold SlotDetector.norm mid
    rw [hit1 v b R hb hR hret hg]
    exact slot1 v hv k
  · subst r
    let mid := [b-1] ++ piece b (R-2) ++ [b-1]
    have eq : ls = (pre ++ [b-1]) ++ (b :: (mid ++ [b])) ++ ([b-1] ++ post) := by
      simp [he,triple,mid,List.append_assoc]
    have hf := H _ (chainWindow_factor_of_list (r:=1) (s:=1) eq (by omega) (by omega))
    apply trigger seg mid (by simp [mid]) (v+4) 1 (v+7-10) 0 (by omega) (by omega)
      (by simp; omega) (by simp) _ hf
    intro k
    unfold SlotDetector.norm mid
    rw [hit2 v b R hb hR hret hg]
    exact slot2 v hv k

theorem actualAvoid (m : ℕ) (hm : 6 ≤ m)
    {k : ℕ} (he : k = 3*m+1) {hk : 7 ≤ k} {p : OverlapPath k}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m-2) ls seg.deficitString)
    (hR : 3 ≤ GeneralAlt.publicReturn m) :
    Avoid (2*m-1) (GeneralAlt.publicReturn m) ls := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
  have hk' : k=v+8 := by omega
  subst hk'
  have hS : v+7=3*m := by omega
  have transport (s : ℕ) (e : s = 3*m) (hs : 7 ≤ s) :
      cellG s hs^(2*m-1) = (cellG s hs)⁻¹ ∧
      ((cellRho s hs * cellG s hs^(2*m-1)) *
       (cellRho s hs * cellG s hs^(2*m-1-1)))^(GeneralAlt.publicReturn m) = 1 := by
    subst s
    constructor
    · apply eq_inv_iff_mul_eq_one.mpr
      rw [← pow_succ,show 2*m-1+1=2*m by omega]
      exact cellG_return_residue0 m hs
    · have ht := alternating_pair_power m (by omega) hs
      rw [show 2*m-1-1=2*m-2 by omega]
      apply reversed_pair_return
      simpa only [mul_assoc] using ht
  obtain ⟨hg,hr⟩ := transport (v+7) hS (by omega)
  rw [show 3*m-2=v+5 by omega] at H
  exact avoidSlots v _ _ (by omega) (by omega) hR hg hr seg H
end Flank
#print axioms Flank.actualAvoid
