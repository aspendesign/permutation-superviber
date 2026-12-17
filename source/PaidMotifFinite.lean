import PaidMotif
import CollisionFormula

namespace PaidMotif
open GeneralAlt.CollisionFormula
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
set_option maxRecDepth 180000
set_option maxHeartbeats 20000000

/-- Direct coordinates in Jung's slot predicate, with ordinary kernel
reduction only. The cell indices are absolute, not per-copy indices. -/
theorem hitsPaid13 : collision (12-7) (repeatedCells (cells 7 3) 2) := by
  refine ⟨(⟨6, by decide⟩, 1, 2), (⟨44, by decide⟩, 0, 0), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem hitsPaid16 : collision (15-7) (repeatedCells (cells 9 7) 7) := by
  refine ⟨(⟨0, by decide⟩, 1, 1), (⟨677, by decide⟩, 0, 0), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem hitsPaid19 : collision (18-7) (repeatedCells (cells 11 65) 2) := by
  refine ⟨(⟨38, by decide⟩, 15, 6), (⟨2668, by decide⟩, 1, 0), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem actualPaid13 {hk : 7 ≤ 13} {p : OverlapPath 13} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 10 (repeatedCells (cells 7 3) 2) seg.deficitString :=
  excludes_at (n:=12) (by decide) hitsPaid13 seg

theorem actualPaid16 {hk : 7 ≤ 16} {p : OverlapPath 16} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 13 (repeatedCells (cells 9 7) 7) seg.deficitString :=
  excludes_at (n:=15) (by decide) hitsPaid16 seg

theorem actualPaid19 {hk : 7 ≤ 19} {p : OverlapPath 19} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 16 (repeatedCells (cells 11 65) 2) seg.deficitString :=
  excludes_at (n:=18) (by decide) hitsPaid19 seg

theorem hitsPaid22 : collision (21-7) (repeatedCells (cells 13 6) 2) := by
  refine ⟨(⟨8, by decide⟩, 0, 6), (⟨265, by decide⟩, 0, 0), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem hitsPaid25 : collision (24-7) (repeatedCells (cells 15 119) 2) := by
  refine ⟨(⟨9, by decide⟩, 0, 6), (⟨6862, by decide⟩, 0, 0), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem actualPaid22 {hk : 7 ≤ 22} {p : OverlapPath 22} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 19 (repeatedCells (cells 13 6) 2) seg.deficitString :=
  excludes_at (n:=21) (by decide) hitsPaid22 seg

theorem actualPaid25 {hk : 7 ≤ 25} {p : OverlapPath 25} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 22 (repeatedCells (cells 15 119) 2) seg.deficitString :=
  excludes_at (n:=24) (by decide) hitsPaid25 seg

end PaidMotif
#print axioms PaidMotif.actualPaid13
#print axioms PaidMotif.actualPaid16
#print axioms PaidMotif.actualPaid19

#print axioms PaidMotif.actualPaid22
#print axioms PaidMotif.actualPaid25
