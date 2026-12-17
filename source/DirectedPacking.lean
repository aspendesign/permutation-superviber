
import DirectedFragment
import SuperpermutationLowerBound.Refinement.GeometryPacking
import DirectedScore
import PaidTwo
import bridge.GenericTransfer
import AlmanacDefs


namespace DirectedPacking
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement

theorem actual_noEdges (m : ℕ) (hm : 4 ≤ m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    {cs tail : List Chunk} (hcs : ((cs ++ tail).map Chunk.chains).flatten = ls) :
    noEdges m cs := by
  intro pre src dst post he hh
  apply actual_directed_tile_edges m hm segment H hh.1 hh.2
    (pre := (pre.map Chunk.chains).flatten)
    (post := ((post ++ tail).map Chunk.chains).flatten)
  rw [← hcs, he]
  simp [List.append_assoc]

def priceP (m : ℕ) : ℚ := twoMean m + ((m : ℚ) + 5)/2
def priceT (m : ℕ) : ℚ := 2 * twoMean m - 1

theorem score_sum (m : ℕ) (cs : List Chunk) :
    (cs.map (score m)).sum =
      priceT m * (((cs.map Chunk.chains).flatten).length : ℚ) -
        2 * (((cs.map Chunk.chains).flatten).sum : ℚ) := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp [score, priceT, Chunk.tile, Chunk.chains, Tile.loss,
      Nat.cast_add, ih] <;> ring

theorem sum_directed (m : ℕ) (hm : 4 ≤ m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    (hbound : ∀ x ∈ ls, x ≤ twoMax m)
    (hsucc : TwoSuccessors m ls) (hne : ls ≠ []) :
    2 * (ls.sum : ℚ) ≤ 2 * priceP m + priceT m * ((ls.length : ℚ)-1) := by
  let cs := greedyChunks (twoThreshold m) ls
  have hcs : cs ≠ [] := greedyChunks_ne_nil _ hne
  let fin := cs.getLast hcs
  have hsplit : cs = cs.dropLast ++ [fin] := (List.dropLast_concat_getLast hcs).symm
  have hvalid := greedy_two_valid m ls hbound hsucc
  have hflatten : (cs.map Chunk.chains).flatten = ls := greedyChunks_flatten _ _
  have hedge : noEdges m cs.dropLast := actual_noEdges m hm segment H (tail := [fin])
    (by rw [← hsplit]; exact hflatten)
  have htotal := total_score m hm cs.dropLast hvalid.interior hedge
  have hf : -((m : ℚ) + 4) ≤ score m fin := by
    have hl := twoFinal_loss m (by omega) fin (hvalid.last hcs)
    have hsz : (fin.tile.chains : ℚ) ≤ 2 := by cases fin <;> norm_num [Chunk.tile]
    unfold score
    linarith
  have heval := score_sum m cs
  rw [hflatten] at heval
  have happ : (cs.map (score m)).sum =
      (cs.dropLast.map (score m)).sum + score m fin := by
    conv_lhs => rw [hsplit]
    simp
  rw [happ] at heval
  dsimp [priceP, priceT] at *
  linarith

open SuperpermutationLowerBound in
theorem actual_packing (m : ℕ) (hm : 4 ≤ m) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2+1) (by omega)
      (priceP m) (priceT m) := by
  intro P hP segment
  change ChainPacking (3*m+2-2) (priceP m) (priceT m) segment.deficitString
  have hn : 7 ≤ 3*m+2 := by omega
  have hold := actual_segment_returnAvoidance hn segment
  have hmod : (3*m+2) % 3 = 2 := by omega
  have hdiv : (3*m+2) / 3 = m := by omega
  have hperiod : period (3*m+2) = twoMax m + 1 := by
    simp [period, hmod, hdiv, twoMax]
    ring
  have hbasic : BasicCellAvoidance (3*m+2-2) (twoMax m+1)
      segment.deficitString := by simpa only [hperiod] using hold.basic
  have hlocal : ResidueTwoAvoidance (3*m+2-2) (twoThreshold m)
      segment.deficitString := by simpa [hdiv, twoThreshold] using hold.residueTwo hmod
  intro gaps hg before after hd
  let ls := chainLengths (3*m+2-2) gaps
  have hreal : RealizesChains (3*m+2-2) ls segment.deficitString :=
    realizes_chainLengths (by omega) hg hd
  have hpos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive _ gaps
  have hne : ls ≠ [] := chainLengthsFrom_nonempty _ 1 gaps
  have hs : 2 * (ls.sum : ℚ) ≤ 2 * priceP m + priceT m * ((ls.length : ℚ)-1) := by
    by_cases hl : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by omega : 1 ≤ twoMax m+1) hreal hpos hbasic hl
      simp only [Nat.add_sub_cancel] at hb
      exact sum_directed m hm segment hreal hb
        (twoSuccessors_of_avoidance (by omega) hreal hpos hlocal) hne
    · have hlen : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x : ℚ) ≤ (twoMax m : ℚ) + 1 := by exact_mod_cast hb
      rw [hx]
      simp only [List.sum_singleton, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.cast_one, sub_self, mul_zero, add_zero]
      dsimp [priceP]
      have hh := twoMean_max m (by omega)
      linarith
  dsimp [ls] at hs
  rw [chainLengths_sum, chainLengths_length] at hs
  push_cast at hs
  simpa only [show 3*m+2-2-2 = 3*m-2 by omega, add_sub_cancel_right] using hs

theorem admissible_directed (m : ℕ) (hm : 4 ≤ m) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+2) (priceP m) (priceT m) := by
  have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm
  have hv : ((twoThreshold m : ℕ) : ℚ) = 2*(m:ℚ)*(m+1) := by simp [twoThreshold]
  have hmean := twoMean_threshold m (by omega)
  have hmu : 12 ≤ twoMean m := by
    have hh : (0 : ℚ) ≤ (m:ℚ) * ((m:ℚ)-4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hp : 1 ≤ priceP m := by dsimp [priceP]; linarith
  have hpt : priceP m ≤ priceT m := by
    dsimp [priceP, priceT]
    have hh : (0 : ℚ) ≤ (m:ℚ) * ((m:ℚ)-4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have ht : 0 < priceT m := by linarith
  refine ⟨by omega, by linarith, hpt, ht, ?_⟩
  have hscale : (10 : ℚ) ≤ ((3*m+2 : ℕ) : ℚ)-4 := by
    push_cast
    linarith
  have hmult := mul_le_mul_of_nonneg_left hscale (le_of_lt ht)
  linarith

/-- A full word-level branch, using the Almanac's current word predicate. -/
theorem word_lower_directed (m : ℕ) (hm : 4 ≤ m)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (priceP m) (priceT m) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [Nat.add_sub_cancel] using admissible_directed m hm
  · exact actual_packing m hm
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

noncomputable def branchBound (n : ℕ) : ℕ :=
  let m := n / 3 - 1
  SuperpermutationLowerBound.ChainReturns.bound n (priceP m) (priceT m)

def DirectedLowerBound : Prop :=
  ∀ n : ℕ, 15 ≤ n → n % 3 = 0 → ∀ w : Almanac.Word n,
    Almanac.IsSuperpermutation n w → branchBound n ≤ w.length

theorem checked_directed : DirectedLowerBound := by
  intro n hn hmod
  have hex : ∃ m : ℕ, 4 ≤ m ∧ n = 3*m+2+1 :=
    ⟨n/3-1, by omega, by omega⟩
  obtain ⟨m, hm, rfl⟩ := hex
  intro w hw
  have hidx : (3*m+2+1)/3-1 = m := by omega
  simpa [branchBound, hidx] using word_lower_directed m hm w hw

end DirectedPacking
#print axioms DirectedPacking.actual_packing

#print axioms DirectedPacking.word_lower_directed

#print axioms DirectedPacking.checked_directed
