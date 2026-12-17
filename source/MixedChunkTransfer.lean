import MixedLedger
import MixedActual
import MixedUnit
import MixedPrice

namespace MixedStrips
open _root_.ChainReturns
open SuperpermutationLowerBound.Refinement

def meanNat (m : ℕ) := m*m+m-1
def charge (m : ℕ) (x : Chunk) := meanNat m * x.tile.chains - x.chains.sum

theorem meanNat_cast (m : ℕ) (hm : 3 ≤ m) : (meanNat m : ℚ) = oneMean m := by
  have h : 1 ≤ m*m+m := by omega
  rw [meanNat,Nat.cast_sub h]
  push_cast
  unfold oneMean
  ring

theorem loss_cast (m : ℕ) (hm : 3 ≤ m) (x : Chunk) (hx : OneInterior m x) :
    (charge m x : ℚ) = x.tile.loss (oneMean m) := by
  have hc : (x.chains.sum : ℚ) = x.tile.chainLength := by
    cases x <;> simp [Chunk.chains,Chunk.tile]
  have hn : 0 ≤ x.tile.loss (oneMean m) :=
    (oneInterior_pay m hm x hx).elim (fun h => h ▸ le_rfl) (fun h => by linarith)
  have hq : (x.chains.sum : ℚ) ≤ (meanNat m : ℚ)*(x.tile.chains : ℚ) := by
    rw [meanNat_cast m hm,hc]
    simpa [Tile.loss,sub_nonneg] using hn
  have h : x.chains.sum ≤ meanNat m * x.tile.chains := by exact_mod_cast hq
  rw [charge,Nat.cast_sub h,Nat.cast_mul,meanNat_cast m hm,hc,Tile.loss]

theorem charge_eff (m : ℕ) (hm : 3 ≤ m) : charge m (effChunk m) = 0 := by
  have hi : OneInterior m (effChunk m) := by simp [OneInterior,effChunk]
  have hc := loss_cast m hm _ hi
  rw [(oneInterior_zero_iff m hm _ hi).2 rfl] at hc
  exact_mod_cast hc

theorem charge_pos (m : ℕ) (hm : 3 ≤ m) (x : Chunk) (hx : OneInterior m x)
    (hne : x ≠ effChunk m) : 1 ≤ charge m x := by
  by_contra h
  have h0 : charge m x = 0 := by omega
  apply hne
  apply (oneInterior_zero_iff m hm x hx).1
  rw [← loss_cast m hm x hx,h0,Nat.cast_zero]

theorem charge_unit (m : ℕ) (hm : 3 ≤ m) (x : Chunk) (hx : OneInterior m x)
    (h : charge m x = 1) : x = aChunk m ∨ x = bChunk m := by
  apply interior_unit_class m hm x hx
  rw [← loss_cast m hm x hx,h,Nat.cast_one]

def chunkCells (xs : List Chunk) : List Bool :=
  completedChains (xs.map Chunk.chains).flatten

theorem chunkCells_append (xs ys : List Chunk) :
    chunkCells (xs++ys) = chunkCells xs ++ chunkCells ys := by
  simp [chunkCells,completedChains_append]

theorem effCells (m k : ℕ) :
    chunkCells (List.replicate k (effChunk m)) = repeatedCells (eff (onePeriod m-1) (m-1)) k := by
  simpa [chunkCells,effChunk,eff,Chunk.chains] using
    completed_replicate_pairs (onePeriod m-1) (m-1) k

theorem aCells (m : ℕ) :
    chunkCells [aChunk m] = leftUnit (onePeriod m-1) (m-1) := by
  simpa [aChunk,leftUnit,chunkCells,Chunk.chains,show onePeriod m-1-1=onePeriod m-2 by omega] using
    completed_pair_chains (onePeriod m-2) (m-1)

theorem bCells (m : ℕ) :
    chunkCells [bChunk m] = rightUnit (onePeriod m-1) (m-1) := by
  simpa [bChunk,rightUnit,chunkCells,Chunk.chains,show m-1-1=m-2 by omega] using
    completed_pair_chains (onePeriod m-1) (m-2)

theorem eCells (m : ℕ) : chunkCells [effChunk m] = eff (onePeriod m-1) (m-1) := by
  simpa [effChunk,eff,chunkCells,Chunk.chains] using completed_pair_chains (onePeriod m-1) (m-1)

theorem interior_factor {a m : ℕ} {ls d : List ℕ}
    (H : RealizesChains a ls d) (hne : ls ≠ []) {pat : List Chunk} (hp : pat ≠ [])
    (hf : Packing.Factor pat (greedyChunks m ls).dropLast) :
    CellFactor a (chunkCells pat) d := by
  let cs := greedyChunks m ls
  have hcs : cs ≠ [] := greedyChunks_ne_nil m hne
  obtain ⟨l,r,he⟩ := hf
  have he' : cs = l ++ pat ++ (r ++ [cs.getLast hcs]) := by
    calc
      cs = cs.dropLast ++ [cs.getLast hcs] := (List.dropLast_concat_getLast hcs).symm
      _ = _ := by
        change cs.dropLast = _ at he
        rw [he]
        simp only [List.append_assoc]
  exact H _ (completed_chunk_factor (greedyChunks_flatten m ls) hp (by simp) he')

theorem sum_charge_cast (m : ℕ) (hm : 3 ≤ m) (xs : List Chunk)
    (h : ∀ x∈xs, OneInterior m x) :
    ((xs.map (charge m)).sum : ℚ) = ((xs.map Chunk.tile).map (Tile.loss (oneMean m))).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,loss_cast m hm a (h a (by simp)),
      ih (fun x hx => h x (by simp [hx]))]

theorem chain_sum_mixed {a m R : ℕ} (hm : 3 ≤ m) (hR : 2 ≤ R)
    {ls d : List ℕ} (H : RealizesChains a ls d)
    (hbound : ∀ x ∈ ls, x ≤ onePeriod m - 1)
    (hsucc : OneSuccessors m ls) (hne : ls ≠ [])
    (hE : ¬ CellFactor a (repeatedCells (eff (onePeriod m-1) (m-1)) R) d)
    (hB : ¬ CellFactor a (patternRight (onePeriod m-1) (m-1) R) d)
    (hA : ¬ CellFactor a (patternLeft (onePeriod m-1) (m-1) R) d) :
    2*(ls.sum : ℚ) ≤ 2*priceP m R + priceT m R*((ls.length : ℚ)-1) := by
  let cs := greedyChunks m ls
  let xs := cs.dropLast
  have hcs : cs ≠ [] := greedyChunks_ne_nil m hne
  let last := cs.getLast hcs
  have hvalid := greedy_one_valid m ls hbound hsucc
  have hi : ∀ x∈xs, OneInterior m x := fun x hx => hvalid.interior x hx
  have hexE : ¬ Packing.Factor (List.replicate (R-1+1) (effChunk m)) xs := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
    intro hf
    apply hE
    simpa only [effCells] using interior_factor H hne (by simp; omega) hf
  have hexB : ¬ Packing.Factor (List.replicate (R-1) (effChunk m) ++ [bChunk m] ++ [effChunk m]) xs := by
    intro hf
    apply hB
    simpa only [chunkCells_append,effCells,bCells,eCells,patternRight,strip] using
      interior_factor H hne (by simp) hf
  have hexA : ¬ Packing.Factor (List.replicate (R-1) (effChunk m) ++ [aChunk m] ++
      List.replicate (R-1) (effChunk m) ++ [aChunk m] ++ List.replicate (R-1) (effChunk m)) xs := by
    intro hf
    apply hA
    simpa only [chunkCells_append,effCells,aCells,patternLeft,strip] using
      interior_factor H hne (by simp) hf
  obtain ⟨runs,U,hs,hc,hn,hcost,hU,hlen⟩ := Packing.ledger
    (effChunk m) (aChunk m) (bChunk m) (charge m) xs (R-1) (by omega) (charge_eff m hm)
    (fun x hx => charge_pos m hm x (hi x hx))
    (fun x hx => charge_unit m hm x (hi x hx)) hexE hexB hexA
  have htiles : xs.map Chunk.tile ++ [last.tile] = greedyTiles m ls := by
    rw [← greedyChunks_tiles]
    change xs.map Chunk.tile ++ [last.tile] = cs.map Chunk.tile
    rw [← List.dropLast_concat_getLast hcs]
    simp [xs,last]
  have hsize : ∀ tile ∈ xs.map Chunk.tile ++ [last.tile], tile.chains ≤ 2 := by
    rw [htiles]
    intro tile ht
    rcases greedyTiles_sizes m ls tile ht with h | h <;> omega
  have hcount := tile_count_le_twice_length _ hsize
  simp only [List.length_append,List.length_map,List.length_singleton] at hcount
  rw [htiles,greedyTiles_chainCount] at hcount
  have hq : ls.length ≤ 2*(U+mass runs)+2 := by omega
  have hlast := oneFinal_loss m hm last (hvalid.last hcs)
  have hloss := tile_loss_sum (oneMean m) (xs.map Chunk.tile ++ [last.tile])
  rw [htiles,greedyTiles_chainCount,greedyTiles_chainLength] at hloss
  rw [← htiles] at hloss
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hloss
  rw [← sum_charge_cast m hm xs hi] at hloss
  have htotal : (ls.sum : ℚ) ≤ oneMean m*(ls.length : ℚ)-(xs.map (charge m)).sum+(m:ℚ)^2 := by
    linarith
  exact chain_price_of_runs m R _ U _ _ hR runs hs hc hn hcost hU hq htotal

end MixedStrips
#print axioms MixedStrips.chain_sum_mixed
