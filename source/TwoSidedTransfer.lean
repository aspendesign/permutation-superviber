import MixedChunkTransfer
import TwoSidedActual
import TwoSidedLedger
import TwoSidedPrice

namespace MixedStrips.TwoSided
open _root_.ChainReturns
open SuperpermutationLowerBound.Refinement

theorem chain_sum_two_sided {a m R : ℕ} (hm : 3 ≤ m) (hR : 4 ≤ R)
    {ls d : List ℕ} (H : RealizesChains a ls d)
    (hbound : ∀ x ∈ ls, x ≤ onePeriod m - 1)
    (hsucc : OneSuccessors m ls) (hne : ls ≠ [])
    (hE : ¬ CellFactor a (repeatedCells (eff (onePeriod m-1) (m-1)) R) d)
    (hB : ¬ CellFactor a (patternRight (onePeriod m-1) (m-1) R) d)
    (hAA : ¬ CellFactor a (patternAA (onePeriod m-1) (m-1) R) d)
    (hBA : ¬ CellFactor a (patternBA (onePeriod m-1) (m-1) R) d) :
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
  have hexAA : ¬ Packing.Factor ([effChunk m] ++ [aChunk m] ++
      List.replicate (R-1) (effChunk m) ++ [aChunk m]) xs := by
    intro hf
    apply hAA
    simpa only [chunkCells_append,effCells,eCells,aCells,patternAA,strip] using
      interior_factor H hne (by simp) hf
  have hexBA : ¬ Packing.Factor ([bChunk m] ++ List.replicate (R-1) (effChunk m) ++
      [aChunk m]) xs := by
    intro hf
    apply hBA
    simpa only [chunkCells_append,effCells,bCells,aCells,patternBA,strip] using
      interior_factor H hne (by simp) hf
  obtain ⟨runs,U,hs,hc,hn,hcost,hU,hlen⟩ := new_ledger
    (effChunk m) (aChunk m) (bChunk m) (charge m) xs (R-1) (by omega) (charge_eff m hm)
    (fun x hx => charge_pos m hm x (hi x hx))
    (fun x hx => charge_unit m hm x (hi x hx)) hexE hexB hexAA hexBA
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
  exact sharper_price m R _ U _ _ hR runs hs hc hn hcost hU hq htotal

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.chain_sum_two_sided
