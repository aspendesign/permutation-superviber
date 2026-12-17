module

public import pairs.ActualSquare
public import pairs.GreedyChunks
public import SuperpermutationLowerBound.Refinement.ChainTrapEncoding

@[expose] public section

namespace SuperpermutationLowerBound.Refinement

open _root_.ChainReturns

/-- The cells strictly before the second selected full run, starting at the
first selected cell rather than at either tile boundary. -/
def directedPrefix (m : ℕ) : List Bool :=
  (List.replicate (m+1) false ++ [true]) ++
    completedChain (twoMax m) ++ List.replicate m false

/-- The forced repeated class needs neither the preceding long chain nor the
last part of the following short chain. -/
def directedCells (m : ℕ) : List Bool := directedPrefix m ++ [false]

theorem directedPrefix_norm (m : ℕ) (hm : 2 ≤ m) (hn : 7 ≤ 3*m+2) :
    cellNormalization (3*m+2) hn (directedPrefix m) =
      cellG (3*m+2) hn ^ m * cellRho (3*m+2) hn *
        (cellG (3*m+2) hn)⁻¹ * cellRho (3*m+2) hn *
        cellG (3*m+2) hn ^ (m+2) := by
  let g := cellG (3*m+2) hn
  have hb : 1 ≤ twoMax m := by dsimp [twoMax]; nlinarith
  have hpow : g ^ (twoMax m) = g⁻¹ := by
    have hp : twoMax m + 1 = (m+1)*(2*m+1) := by unfold twoMax; ring
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_succ, hp]
    exact cellG_return_residue2 m hn
  simp only [directedPrefix, cellNormalization_append,
    cellNormalization_replicate_false, cellNormalization_singleton_true,
    completedChain_normalization _ hn _ hb]
  change g^m * (cellRho (3*m+2) hn * g^(twoMax m)) *
    (cellRho (3*m+2) hn * g * g^(m+1)) = _
  rw [hpow, mul_assoc (cellRho (3*m+2) hn) g, ← pow_succ']
  group <;> rfl

theorem directed_cells_cons (m : ℕ) :
    directedCells m = false :: (List.replicate m false ++ [true] ++
        completedChain (twoMax m) ++ List.replicate m false ++ [false]) := by
  simp [directedCells, directedPrefix, List.replicate_succ, List.append_assoc]

theorem actual_directed_fragment_avoidance (m : ℕ) (hm : 2 ≤ m)
    (hn : 7 ≤ 3*m+2)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m+2-2) (directedCells m) segment.deficitString := by
  intro hf
  obtain ⟨start, h⟩ := hf.exists_patternAt
  obtain ⟨e, he⟩ := h.cellWord_initial_coordinates hn
  have hstart : start < segment.length := by
    have hh := h.1
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    omega
  have hfirst := h
  rw [directed_cells_cons] at hfirst
  have hfirst' : PatternAt segment start
      (cellWord (3*m+2-2) [] ++ (cellDigits (3*m+2-2) false ++
        (cellWord (3*m+2-2) (List.replicate m false ++ [true] ++
          completedChain (twoMax m) ++ List.replicate m false ++ [false]) ++ [2,0]))) := by
    simpa only [cellWord_cons, cellWord_nil, List.nil_append, List.append_assoc] using hfirst
  have hsecond' : PatternAt segment start
      (cellWord (3*m+2-2) (directedPrefix m) ++
        (cellDigits (3*m+2-2) false ++ [2,0])) := by
    simpa only [directedCells, cellWord_append, cellWord_cons,
      cellWord_nil, List.append_nil, List.append_assoc] using h
  obtain ⟨old, hold, holdLength, holdEntry⟩ :=
    hfirst'.full_after_cells hn hstart e he (3*m+2-4) (by omega)
  obtain ⟨new, hnew, hnewLength, hnewEntry⟩ :=
    hsecond'.full_after_cells hn hstart e he 0 (by omega)
  have horder : old.val < new.val := by
    rw [hold, hnew]
    have hpos : 3*m+2-2 ≤ (cellWord (3*m+2-2) (directedPrefix m)).length := by
      simp only [directedPrefix, List.replicate_succ, List.cons_append,
        cellWord_cons, List.length_append, cellDigits, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, List.length_replicate]
      omega
    simp only [cellWord_nil, List.length_nil]
    omega
  have hquot :
      cellNormalization (3*m+2) hn (directedPrefix m) *
        (cellNormalization (3*m+2) hn [])⁻¹ =
      cellG (3*m+2) hn ^ m * cellRho (3*m+2) hn *
        (cellG (3*m+2) hn)⁻¹ * cellRho (3*m+2) hn *
        cellG (3*m+2) hn ^ (m+2) := by
    simpa using directedPrefix_norm m hm hn
  have hcollision := square_entries_of_quotient m hm hn
    (cellNormalization (3*m+2) hn [])
    (cellNormalization (3*m+2) hn (directedPrefix m)) hquot e
  have hequal : (segment.actualRun old).entry =
      runMapPower (by omega) (3*m+2-2) (segment.actualRun new).entry := by
    rw [holdEntry, hnewEntry]
    simpa only [fullRunMapPower, Function.iterate_zero_apply] using hcollision
  have hne := segment_actualRun_slots_ne segment old new horder 0 (3*m+2-2)
    (by rw [holdLength]; omega) (by rw [hnewLength]; omega)
  apply hne
  simpa only [runMapPower, Function.iterate_zero_apply] using
    (congrArg rotationClass hequal)

theorem directedCells_chainWindow (m : ℕ) :
    directedCells m = chainWindow (m+1) (m+1) [twoMax m] := by
  have he : List.replicate (m+1) false = List.replicate m false ++ [false] := by
    rw [List.replicate_add]
    rfl
  conv_rhs => unfold chainWindow; arg 2; rw [he]
  simp [directedCells, directedPrefix, completedChain, chainCells, List.append_assoc]

/-- A chain of length at least m+2, an exact maximal chain, and another chain
of length at least m+2 cannot be consecutive in the same actual segment. -/
theorem actual_directed_chain_triple (m : ℕ) (hm : 2 ≤ m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} {x y : ℕ}
    (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    (hx : m+2 ≤ x) (hy : m+2 ≤ y)
    (hls : ls = pre ++ [x,twoMax m,y] ++ post) : False := by
  apply actual_directed_fragment_avoidance m hm (by omega) segment
  apply H
  rw [directedCells_chainWindow]
  exact chainWindow_factor_of_list (middle := [twoMax m]) (by simpa using hls) hx hy

/-- All six directed edges used in the counting proof are forbidden in an
actual segment. The maximal singleton is handled by the same symbolic factor,
without a special finite certificate for the first value m = 4. -/
theorem actual_directed_tile_edges (m : ℕ) (hm : 4 ≤ m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} {src dst : Chunk}
    (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    (hsrc : src = .pair (twoMax m) (twoThreshold m-2) ∨
      src = .pair (twoMax m-1) (twoThreshold m-2) ∨
      src = .single (twoThreshold m))
    (hdst : dst = .pair (twoMax m) (twoThreshold m-2) ∨
      dst = .pair (twoMax m) (twoThreshold m-3))
    (he : ls = pre ++ src.chains ++ dst.chains ++ post) : False := by
  have hv : m + 5 ≤ twoThreshold m := by dsimp [twoThreshold]; nlinarith
  have h₁ : ∃ ext a, src.chains = ext ++ [a] ∧ m+2 ≤ a := by
    rcases hsrc with h | h | h
    · exact ⟨[twoMax m], twoThreshold m-2, by simp [h, Chunk.chains], by omega⟩
    · exact ⟨[twoMax m-1], twoThreshold m-2, by simp [h, Chunk.chains], by omega⟩
    · exact ⟨[], twoThreshold m, by simp [h, Chunk.chains], by omega⟩
  have h₂ : ∃ b, dst.chains = [twoMax m,b] ∧ m+2 ≤ b := by
    rcases hdst with h | h
    · exact ⟨twoThreshold m-2, by simp [h, Chunk.chains], by omega⟩
    · exact ⟨twoThreshold m-3, by simp [h, Chunk.chains], by omega⟩
  obtain ⟨ext,a,ha,hpa⟩ := h₁
  obtain ⟨b,hb,hpb⟩ := h₂
  apply actual_directed_chain_triple m (by omega) segment H hpa hpb (pre:=pre++ext) (post:=post)
  simpa [ha, hb, List.append_assoc] using he

end SuperpermutationLowerBound.Refinement

#print axioms SuperpermutationLowerBound.Refinement.actual_directed_fragment_avoidance

#print axioms SuperpermutationLowerBound.Refinement.actual_directed_tile_edges
