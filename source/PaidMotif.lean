module
public import alternation.AlternatingFactors
public import pairs.CompletedFactors
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace PaidMotif
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

/-- The completed chain pattern for an odd alternating piece with 1 at
both ends in the loss encoding. -/
def piece (b R : ℕ) : List ℕ := alternatingLengths (b-1) b (R-1)

def cells (b R : ℕ) : List Bool := completedChains (piece b R)

def blocks (b R r : ℕ) : List ℕ := (List.replicate r (piece b R)).flatten

theorem piece_ne_nil (b R : ℕ) : piece b R ≠ [] :=
  alternatingLengths_nonempty _ _ _

theorem piece_length (b R : ℕ) (hR : 1 ≤ R) :
    (piece b R).length = 2*R-1 := by
  unfold piece
  rw [alternatingLengths_length]
  omega

theorem cells_ne_nil (b R : ℕ) : cells b R ≠ [] := by
  simp [cells, completedChains_eq _ (piece_ne_nil b R)]

theorem blocks_ne_nil (b R r : ℕ) (hr : 0 < r) : blocks b R r ≠ [] := by
  cases r with
  | zero => omega
  | succ r => simp [blocks, List.replicate_succ, piece_ne_nil]

theorem blocks_complete (b R r : ℕ) :
    completedChains (blocks b R r) = repeatedCells (cells b R) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [blocks, List.replicate_succ, List.flatten_cons, completedChains_append,
      repeatedCells, cells]
    rw [← blocks, ih]
    rfl

/-- A genuine following chain suffices to close the last copy. -/
theorem blocks_factor {a b R r : ℕ} {ls d pre post : List ℕ}
    (hr : 0 < r) (hp : post ≠ [])
    (hreal : RealizesChains a ls d) (he : ls = pre ++ blocks b R r ++ post) :
    CellFactor a (repeatedCells (cells b R) r) d := by
  have hf := completedChains_factor pre (blocks b R r) post
    (blocks_ne_nil b R r hr) hp
  rw [blocks_complete] at hf
  apply hreal _
  rwa [he]

theorem actual_motif_return (s b R r : ℕ) (hs : 7 ≤ s) (hr : 0 < r)
    {hk : 7 ≤ s+1} {p : OverlapPath (s+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    (hret : (cellNormalization s hs (cells b R))^r = 1) :
    ¬ CellFactor (s-2) (repeatedCells (cells b R) r) segment.deficitString := by
  apply actual_identity_cell_avoidance s hs p hp segment
  · exact repeatedCells_ne_nil (cells_ne_nil b R) hr
  · simpa only [repeatedCells_normalization] using hret

noncomputable def cap (s b R : ℕ) (hs : 7 ≤ s) : ℕ :=
  max 2 (orderOf (cellNormalization s hs (cells b R)))

theorem cap_ge (s b R : ℕ) (hs : 7 ≤ s) : 2 ≤ cap s b R hs := le_max_left _ _

theorem cap_return (s b R : ℕ) (hs : 7 ≤ s) :
    (cellNormalization s hs (cells b R))^(cap s b R hs) = 1 := by
  let g := cellNormalization s hs (cells b R)
  have hpos : 0 < orderOf g := orderOf_pos g
  change g ^ max 2 (orderOf g) = 1
  by_cases hh : 2 ≤ orderOf g
  · rw [max_eq_right hh]; exact pow_orderOf_eq_one g
  · have h1 : orderOf g = 1 := by omega
    have hg : g = 1 := by simpa [h1] using pow_orderOf_eq_one g
    simp [hg]

theorem actual_motif_cap (s b R : ℕ) (hs : 7 ≤ s)
    {hk : 7 ≤ s+1} {p : OverlapPath (s+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (s-2) (repeatedCells (cells b R) (cap s b R hs))
      segment.deficitString :=
  actual_motif_return s b R (cap s b R hs) hs
    (lt_of_lt_of_le (by decide) (cap_ge s b R hs)) segment (cap_return s b R hs)

/-- The transferable implication: whenever the chain factor has a
following chain, it cannot contain cap consecutive full paid pieces. -/
theorem actual_motif_chain_exclusion (s b R : ℕ) (hs : 7 ≤ s)
    {hk : 7 ≤ s+1} {p : OverlapPath (s+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} (hpost : post ≠ [])
    (H : RealizesChains (s-2) ls segment.deficitString) :
    ls ≠ pre ++ blocks b R (cap s b R hs) ++ post := by
  intro he
  apply actual_motif_cap s b R hs segment
  exact blocks_factor (lt_of_lt_of_le (by decide) (cap_ge s b R hs)) hpost H he

end PaidMotif
#print axioms PaidMotif.actual_motif_chain_exclusion
