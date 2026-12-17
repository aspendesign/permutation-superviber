import pairs.PaidOne
import MixedRunAccount

namespace MixedStrips
open _root_.ChainReturns
open SuperpermutationLowerBound.Refinement

def effChunk (m : ℕ) := Chunk.pair (onePeriod m-1) (m-1)
def aChunk (m : ℕ) := Chunk.pair (onePeriod m-2) (m-1)
def bChunk (m : ℕ) := Chunk.pair (onePeriod m-1) (m-2)

theorem interior_unit_class (m : ℕ) (hm : 3 ≤ m) (ch : Chunk)
    (hi : OneInterior m ch) (h : ch.tile.loss (oneMean m) = 1) :
    ch = aChunk m ∨ ch = bChunk m := by
  cases ch with
  | single x =>
    have hx : (x:ℚ) ≤ m := by exact_mod_cast hi
    have hmq : (3:ℚ) ≤ m := by exact_mod_cast hm
    have hp : (0:ℚ) ≤ (m:ℚ)*((m:ℚ)-3) := mul_nonneg (by positivity) (sub_nonneg.mpr hmq)
    simp only [Chunk.tile,Tile.loss,Nat.cast_one,oneMean,mul_one] at h
    exfalso
    nlinarith
  | pair x y =>
    obtain ⟨hx,hy⟩ := hi
    have hsum := oneMean_twice m (by omega)
    simp only [Chunk.tile,Tile.loss,Nat.cast_ofNat] at h
    have H : (x:ℚ)+y+1 = ((onePeriod m-1 : ℕ):ℚ)+(m-1 : ℕ) := by linarith
    have Hn : x+y+1 = (onePeriod m-1)+(m-1) := by exact_mod_cast H
    have H0 : 2 ≤ onePeriod m := by unfold onePeriod; nlinarith
    by_cases hz : x=onePeriod m-1
    · right
      have hz' : y=m-2 := by omega
      simp [bChunk,hz,hz']
    · left
      have hz' : x=onePeriod m-2 ∧ y=m-1 := by omega
      simp [aChunk,hz'.1,hz'.2]

end MixedStrips
#print axioms MixedStrips.interior_unit_class
