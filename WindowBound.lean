import Window
namespace Descent
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
open Flank (actualAvoid interior_decomp Flanked)
set_option maxHeartbeats 1800000

def sharp (r q : ℕ) : ℚ := (r:ℚ)-1/((q:ℚ)-1)

theorem sharp_lower (r q : ℕ) (_hr : 3≤r) (hq : 3≤q) : (r:ℚ)-1 ≤ sharp r q := by
  have h : (3:ℚ) ≤ q := by exact_mod_cast hq
  have he : 1/((q:ℚ)-1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  unfold sharp; linarith

theorem sharp_walk {G : Type} [Group G] (r q : ℕ) (hr : 3≤r) (hq : 3≤q) (X Y : G)
    (hx : X^r=1) (hy : Y^q=1) (w : List Step)
    (hg : Good w) (hc : Clear (w.map (move X Y))) :
    (first w : ℚ) ≤ sharp r q * ((second w : ℚ)+1) + 1 := by
  have hh := window r q hr hq X Y hx hy w hg hc
  have h : (second w:ℚ)+((q:ℚ)-1)*first w ≤ ((q:ℚ)-1)*(r*((second w:ℚ)+1)) := by
    have hcast : ((second w + (q-1)*first w:ℕ):ℚ) ≤ (( (q-1)*(r*(second w+1)):ℕ):ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub (show 1≤q by omega)] at hcast
    exact hcast
  have hq' : (3:ℚ) ≤ q := by exact_mod_cast hq
  have hp : 0<(q:ℚ)-1 := by linarith
  apply le_of_mul_le_mul_left _ hp
  have hi : ((q:ℚ)-1)*(1/((q:ℚ)-1))=1 := by field_simp
  have hv := congrArg (fun z : ℚ => z*((second w:ℚ)+1)) hi
  unfold sharp
  linarith only [hv,h,hq']

section
variable (s b R : ℕ) (hs : 7 ≤ s)
local notation "G" => cellG s hs
local notation "H" => cellRho s hs
local notation "A" => (H * G^(b-1))
local notation "B" => (H * G^b)
local notation "N" => cellNormalization s hs
local notation "X" => cellNormalization s hs (cells b (R-3))
local notation "Y" => ((B*A)⁻¹)

theorem window_core (hb : 2≤b) (hR : 12 ≤ R) (r : ℕ) (hr : 5≤r)
    (hX : X^r=1) (hY : (B*A)^R=1) {hk : 7 ≤ s+1} {p : OverlapPath (s+1)}
    {hp : IsBlockAligned p} (segment : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (hreal : RealizesChains (s-2) ls segment.deficitString) :
    Core b R (2/sharp r R) ls := by
  intro pre post xs he hn hf
  have hc := clean_core s b R hs hb segment hreal xs he hn hf
  let a := sharp r R
  have ha : 0 < a := by
    have h := sharp_lower r R (by omega) (by omega)
    have hr5 : (5:ℚ) ≤ r := by exact_mod_cast hr
    dsimp [a]; linarith
  have hg : Good (xs.map (unit R)).reverse := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    simp [unit]
  have hw := sharp_walk r R (by omega) (by omega) X Y hX (by rw [inv_pow,hY,inv_one]) _ hg hc
  have h1 : first (xs.map (unit R)).reverse = xs.length := by
    simp [first,List.map_reverse,List.map_map, Function.comp_def, unit, List.map_const']
  have h2 : second (xs.map (unit R)).reverse = second (xs.map (unit R)) := by
    simp [second,List.map_reverse]
  rw [h1,h2] at hw
  have hlen : (xs.flatten.length:ℚ) + 2*(second (xs.map (unit R)):ℚ) =
      ((2*R-7:ℕ):ℚ)*xs.length := by exact_mod_cast lengths hR xs hf
  change (xs.flatten.length:ℚ) ≤ (((2*R-7:ℕ):ℚ) - 2/a)*xs.length + 2 + 2/a
  have heq := congrArg (fun y : ℚ => y*a) hlen
  change (xs.length:ℚ) ≤ a*((second (xs.map (unit R)):ℚ)+1)+1 at hw
  field_simp
  linarith only [heq,hw]
end
noncomputable def winReduction (m : ℕ) (hm : 6≤m) :=
  2 / sharp (returnCap m hm) (GeneralAlt.publicReturn m)

theorem winReduction_bounds (m : ℕ) (hm : 6≤m) :
    0 ≤ winReduction m hm ∧ winReduction m hm ≤ 1/2 := by
  have hR := Flank.order_ge m hm
  have hr := (returnCap_spec m hm).1
  have h := sharp_lower (returnCap m hm) (GeneralAlt.publicReturn m) (by omega) (by omega)
  have h5 : (5:ℚ) ≤ returnCap m hm := by exact_mod_cast hr
  have h4 : 4 ≤ sharp (returnCap m hm) (GeneralAlt.publicReturn m) := by linarith
  unfold winReduction
  exact ⟨by positivity,(div_le_iff₀ (by linarith)).2 (by linarith)⟩

theorem winPacking (m : ℕ) (hm : 6≤m) (hne : m ≠ 7) :
    let R := GeneralAlt.publicReturn m
    let w := winReduction m hm
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (interceptPrice (2*m-1) (rate R w) (extra w)) (slope (2*m-1) (rate R w)) := by
  intro R w P hP segment
  change ChainPacking (3*m-2) (interceptPrice (2*m-1) (rate R w) (extra w))
    (slope (2*m-1) (rate R w)) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have hR := radius_ge m hm hne
  have hfl : Flanked (2*m-1) R (chainLengths (3*m-2) gaps) :=
    actualAvoid m hm rfl segment hrz (by omega)
  obtain ⟨hr,hx⟩ := returnCap_spec m hm
  have hcore := window_core (3*m) (2*m-1) R (by omega) (by omega) hR (returnCap m hm) hr hx
    (by
      have ht := alternating_pair_power m (by omega) (by omega : 7≤3*m)
      rw [show 2*m-1-1=2*m-2 by omega]
      apply reversed_pair_return
      simpa only [mul_assoc] using ht) segment hrz
  obtain ⟨hw,hw1⟩ := winReduction_bounds m hm
  have H := sumBound m R hm hR hw hw1 (GeneralAlt.public_both m (by omega))
    segment hrz hfl hcore (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  dsimp [w]
  linarith

noncomputable def winLower (m : ℕ) (hm : 6≤m) : ℕ :=
  let R := GeneralAlt.publicReturn m
  let w := winReduction m hm
  SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
    (interceptPrice (2*m-1) (rate R w) (extra w)) (slope (2*m-1) (rate R w))

/-- The sharp group inequality applied to every covering word. -/
theorem window_lower (m : ℕ) (hm : 6≤m) (hne : m ≠ 7)
    (word : Almanac.Word (3*m+1)) (hword : Almanac.IsSuperpermutation (3*m+1) word) :
    winLower m hm ≤ word.length := by
  obtain ⟨hw,hw1⟩ := winReduction_bounds m hm
  obtain ⟨hd,he,he1⟩ := budget _ (radius_ge m hm hne) hw hw1
  unfold winLower
  dsimp only
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact admissible m _ _ hm hd he he1
  · exact winPacking m hm hne
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hword p hp hl
    exact ⟨u,v,h.symm⟩
end Descent
#print axioms Descent.window_lower
