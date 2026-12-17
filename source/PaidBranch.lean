import PaidInterface
import TightGeneral
import AlmanacDefs

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

def C (R r : ℕ) : ℚ := (r : ℚ)*(2*R-1 : ℕ)-2
def E (r : ℕ) : ℚ := 2*((r : ℚ)-1)
def priceP (b R r : ℕ) : ℚ := b + 3/2 + ((r:ℚ)+E r)/(2*C R r)
def priceT (b R r : ℕ) : ℚ := 2*(b:ℚ)-1-(r:ℚ)/C R r

theorem coeffs (R r : ℕ) (hR : 3≤R) (hr : 2≤r) :
    0 < C R r ∧ (r:ℚ) ≤ C R r ∧ 0 ≤ E r ∧ E r ≤ 2*(r:ℚ) := by
  have hrQ : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hRQ : (5:ℚ) ≤ (2*R-1 : ℕ) := by exact_mod_cast (show 5≤2*R-1 by omega)
  have hmul := mul_le_mul_of_nonneg_left hRQ (show (0:ℚ) ≤ r by positivity)
  dsimp [C,E]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem paid_chain_count (s b R r : ℕ) (hb : 7≤b) (hR : 3≤R) (hr : 2≤r)
    {ls d pre post : List ℕ} (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b R) r) d)
    (he : ls = pre ++ interior ls ++ post) (hp : post ≠ [])
    (hbound : ∀ x∈ls, 1≤x ∧ x≤b) (htrap : FourChainTrap b ls)
    (halt : BoundedAlternation (2*R-1) (interiorLosses b ls)) :
    (r:ℚ)*((ls.length-2 : ℕ):ℚ) ≤
      C R r * ((2*lossMass b ls - (ls.length-3)+1 : ℕ):ℚ) + E r := by
  let B : ℚ := ordinaryBadCount b ls
  let W : ℚ := oneCount ls
  let A : ℚ := excessWitness b ls
  let U := badChars b (interior ls)
  let Z := edgeCount (zeroEdge b) (interior ls)
  let J := edgeCount (nearEdge b) (interior ls)
  let N := 2*lossMass b ls - (ls.length-3)+1
  have HS := segment_ledger s b R r (by omega) (by omega) hr hreal hcap he hp
    (chain_piece_cap b R (by omega) (by omega) halt)
  change (r:ℚ)*(interior ls).length ≤ C R r * J +
    (C R r + E r)*(U+Z+1)+(r:ℚ)*U at HS
  rw [interior_length] at HS
  obtain ⟨hc, hcr, he0, her⟩ := coeffs R r hR hr
  have hU : (U:ℚ) ≤ B+W := by
    dsimp [U,B,W]
    rw [bad_chars_interior b ls (by omega) (fun x hx => (hbound x hx).2)]
    exact_mod_cast interiorLosses_removed b ls
  have hZ : (Z:ℚ) ≤ 2*W := by
    dsimp [Z,W]; rw [edge_zero_interior]
    exact_mod_cast doubleMax_count_le_twice_singletons ls hbound htrap
  have hJ : (J:ℚ) ≤ A := by
    dsimp [J,A]; rw [edge_near_interior]
    exact_mod_cast doubleNearMax_count_le_excess (b:=b) (by omega) ls
  have hpay := weighted_defect_payment (b:=b) (by omega) ls hbound htrap
  have hN : 2*B+8*W+A+1 ≤ (N:ℚ) := by
    have hm : 4 ≤ b-3 := by omega
    have hn := Nat.mul_le_mul_right (oneCount ls) (show 8 ≤ 2*(b-3) by omega)
    have ht : 2*ordinaryBadCount b ls + 8*oneCount ls + excessWitness b ls + 1 ≤ N := by
      dsimp [N]
      omega
    dsimp [B,W,A]
    exact_mod_cast ht
  have hrQ : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hRQ : (5:ℚ) ≤ (2*R-1 : ℕ) := by exact_mod_cast (show 5≤2*R-1 by omega)
  have hmul := mul_le_mul_of_nonneg_left hRQ (show (0:ℚ) ≤ r by positivity)
  have hB : (E r+(r:ℚ)) ≤ C R r := by dsimp [C,E]; linarith
  have hW : (3*E r+(r:ℚ)) ≤ 5*C R r := by dsimp [C,E]; linarith
  have a := mul_le_mul_of_nonneg_left hU (show (0:ℚ) ≤ r by positivity)
  have c := mul_le_mul_of_nonneg_left hJ (le_of_lt hc)
  have z := mul_le_mul_of_nonneg_left (show (U:ℚ)+Z+1≤B+3*W+1 by linarith)
    (add_nonneg (le_of_lt hc) he0)
  have n := mul_le_mul_of_nonneg_left hN (le_of_lt hc)
  have p := mul_le_mul_of_nonneg_right hB (show 0≤B by positivity)
  have w := mul_le_mul_of_nonneg_right hW (show 0≤W by positivity)
  change (r:ℚ)*((ls.length-2 : ℕ):ℚ) ≤ C R r*(N:ℚ)+E r
  linarith

theorem from_count (b R r : ℕ) (hR : 3≤R) (hr : 2≤r)
    (ls : List ℕ) (hq : 3≤ls.length) (hbound : ∀ x∈ls, x≤b)
    (hn : ls.length-3≤2*lossMass b ls)
    (h : (r:ℚ)*((ls.length-2:ℕ):ℚ) ≤
      C R r*((2*lossMass b ls-(ls.length-3)+1 : ℕ):ℚ)+E r) :
    2*(ls.sum : ℚ) ≤ 2*priceP b R r + priceT b R r*((ls.length:ℚ)-1) := by
  have hm := sum_add_chain_deficits b ls hbound
  have hmQ : (ls.sum:ℚ)+ (lossMass b ls:ℚ) = (b:ℚ)*ls.length := by exact_mod_cast hm
  obtain ⟨hc,_,_,_⟩ := coeffs R r hR hr
  rw [Nat.cast_sub (show 2≤ls.length by omega),Nat.cast_add,
    Nat.cast_sub hn,Nat.cast_sub hq] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ hc
  have heq : C R r * (2*priceP b R r + priceT b R r*((ls.length:ℚ)-1)) =
      C R r*(2*(b:ℚ)-1)*(ls.length:ℚ) - (r:ℚ)*ls.length +
        4*C R r + 2*r + E r := by
    unfold priceP priceT
    field_simp [ne_of_gt hc]
    <;> ring
  rw [heq]
  linarith only [h, congrArg (fun x : ℚ => C R r*x) hmQ]

end PaidMotif
#print axioms PaidMotif.paid_chain_count
#print axioms PaidMotif.from_count
