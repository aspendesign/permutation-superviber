import TwoSidedRun
import bridge.GenericTransfer
import pairs.ChunkClassification
namespace MixedStrips.TwoSided
open _root_.ChainReturns

def denominator (R : ℕ) : ℚ := (R : ℚ)-1
def priceP (m R : ℕ) : ℚ := (onePeriod m : ℚ)+3/(2*denominator R)
def priceT (m R : ℕ) : ℚ := 2*oneMean m-1/denominator R

theorem sharper_price (m R L U q : ℕ) (sum : ℚ) (hR : 4 ≤ R)
    (runs : List Run) (hs : ∀ x∈runs, x.size ≤ R-1)
    (hc : ∀ x∈runs, 1 ≤ x.afterCost)
    (h : NoInteriorFull (R-1) runs)
    (hcost : (runs.map Run.afterCost).sum ≤ L+1)
    (hU : U ≤ L) (hq : q ≤ 2*(U+mass runs)+2)
    (hloss : sum ≤ oneMean m*q - L + (m:ℚ)^2) :
    2*sum ≤ 2*priceP m R + priceT m R*((q:ℚ)-1) := by
  let d := R-1
  have hz := sharper_mass d L (by dsimp [d]; omega) runs hs hc h hcost
  have hcount : q ≤ 2*d*L+2*d+4 := by
    have he : (d-1)*(L+1)+L+1 = d*(L+1) := by
      calc
        _ = ((d-1)+1)*(L+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
        _ = _ := by rw [Nat.sub_add_cancel (by dsimp [d]; omega : 1 ≤ d)]
    have h1 : U+mass runs+1 ≤ d*(L+1)+2 := by omega
    have h2 := Nat.mul_le_mul_left 2 h1
    simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at h2
    rw [Nat.mul_add] at hq
    omega
  have hcountQ : (q:ℚ) ≤ 2*(d:ℚ)*L+2*(d:ℚ)+4 := by exact_mod_cast hcount
  have hdQ : (d : ℚ) = denominator R := by
    dsimp [d,denominator]
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hdQ] at hcountQ
  have hD : 0 < denominator R := by
    have hrQ : (4:ℚ) ≤ R := by exact_mod_cast hR
    unfold denominator
    linarith
  have hbase : (onePeriod m:ℚ) = oneMean m+(m:ℚ)^2+1 := by
    simp [onePeriod,oneMean]
    ring
  apply le_of_mul_le_mul_left _ hD
  have hlin : denominator R*(2*priceP m R+priceT m R*((q:ℚ)-1)) =
      (2*oneMean m*denominator R-1)*(q:ℚ)+2*denominator R*(m:ℚ)^2+2*denominator R+4 := by
    unfold priceP priceT
    field_simp [ne_of_gt hD]
    rw [hbase]
    ring
  rw [hlin]
  have hl := mul_le_mul_of_nonneg_left hloss (le_of_lt hD)
  linarith only [hl,hcountQ]

theorem strong_admissible (m R : ℕ) (hm : 3 ≤ m) (hR : 4 ≤ R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1)
      (priceP m R) (priceT m R) := by
  have hrQ : (4:ℚ) ≤ R := by exact_mod_cast hR
  have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
  have hpD : 0<denominator R := by unfold denominator; linarith
  have hdi : 1 / denominator R ≤ 1/3 := (div_le_iff₀ hpD).2 (by unfold denominator; linarith)
  have hpin : 3/(2*denominator R) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).2 (by unfold denominator; linarith)
  have hp0 : 0 ≤ 3/(2*denominator R) := by positivity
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

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.sharper_price
#print axioms MixedStrips.TwoSided.strong_admissible
