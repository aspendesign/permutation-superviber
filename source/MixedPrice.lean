import MixedRunAccount
import bridge.GenericTransfer
import pairs.ChunkClassification

namespace MixedStrips
open _root_.ChainReturns

def denominator (R : ℕ) : ℚ := (R : ℚ)-1/3
def priceP (m R : ℕ) : ℚ := (onePeriod m : ℚ)+1/(6*denominator R)
def priceT (m R : ℕ) : ℚ := 2*oneMean m-1/denominator R

theorem chain_price_of_runs (m R L U q : ℕ) (sum : ℚ) (hR : 2 ≤ R)
    (runs : List Run) (hs : ∀ x∈runs, x.size ≤ R-1)
    (hc : ∀ x∈runs, 1 ≤ x.afterCost)
    (h : NoThreeFull (R-1) runs)
    (hcost : (runs.map Run.afterCost).sum ≤ L+1)
    (hU : U ≤ L) (hq : q ≤ 2*(U+mass runs)+2)
    (hloss : sum ≤ oneMean m*q - L + (m:ℚ)^2) :
    2*sum ≤ 2*priceP m R + priceT m R*((q:ℚ)-1) := by
  let d := R-1
  have hrn := counted_runs d L (by dsimp [d]; omega) runs hs hc h hcost
  have hq3 : 3*q ≤ 2*(3*d+2)*L+6*d+8 := by
    rw [show 2*(3*d+2)=2*(3*d-1)+6 by dsimp [d]; omega,Nat.add_mul, Nat.mul_assoc]
    omega
  have hqQ : (3:ℚ)*q ≤ 2*(3*(d:ℚ)+2)*L+6*(d:ℚ)+8 := by exact_mod_cast hq3
  have hdQ : (d:ℚ) = (R:ℚ)-1 := by dsimp [d]; rw [Nat.cast_sub (by omega)]; norm_num
  have hR' : (2:ℚ) ≤ R := by exact_mod_cast hR
  have hp : 0<denominator R := by unfold denominator; linarith
  have hd : denominator R = (d:ℚ)+2/3 := by unfold denominator; linarith
  have hmain : (q:ℚ) ≤ 2*denominator R*L+2*denominator R+4/3 := by
    rw [hd]
    linarith only [hqQ]
  have hbase : (onePeriod m:ℚ) = oneMean m+(m:ℚ)^2+1 := by
    simp [onePeriod,oneMean]
    ring
  apply le_of_mul_le_mul_left _ hp
  have hlin : denominator R*(2*priceP m R+priceT m R*((q:ℚ)-1)) =
      (2*oneMean m*denominator R-1)*(q:ℚ)+2*denominator R*(m:ℚ)^2+
        2*denominator R+4/3 := by
    unfold priceP priceT
    field_simp [ne_of_gt hp]
    rw [hbase]
    ring
  rw [hlin]
  have hl := mul_le_mul_of_nonneg_left hloss (le_of_lt hp)
  linarith only [hl,hmain]

theorem mixed_admissible (m R : ℕ) (hm : 3 ≤ m) (hR : 2 ≤ R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1)
      (priceP m R) (priceT m R) := by
  have hrQ : (2:ℚ) ≤ R := by exact_mod_cast hR
  have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
  have hpD : 0<denominator R := by unfold denominator; linarith
  have hdi : 1 / denominator R ≤ 3/5 := (div_le_iff₀ hpD).2 (by unfold denominator; linarith)
  have hpin : 1/(6*denominator R) ≤ 1/6 :=
    (div_le_iff₀ (by positivity)).2 (by unfold denominator; linarith)
  have hp0 : 0 ≤ 1/(6*denominator R) := by positivity
  have hmi : (0:ℚ) ≤ (m:ℚ)*((m:ℚ)-3) := mul_nonneg (by linarith) (by linarith)
  have hpP : 0 ≤ priceP m R := by
    unfold priceP
    positivity
  have hpPT : priceP m R ≤ priceT m R := by
    simp only [priceP,priceT,onePeriod,oneMean,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hpT : 0<priceT m R := by
    unfold priceT oneMean
    nlinarith
  refine ⟨by omega,hpP,hpPT,hpT,?_⟩
  have hs : (6:ℚ) ≤ ((3*m+1:ℕ):ℚ)-4 := by push_cast; linarith
  have ht := mul_le_mul_of_nonneg_left hs (le_of_lt hpT)
  have hcmp : 4*priceP m R+6 ≤ 6*priceT m R := by
    simp only [priceP,priceT,onePeriod,oneMean,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  linarith

end MixedStrips
#print axioms MixedStrips.chain_price_of_runs
#print axioms MixedStrips.mixed_admissible
