import ReturnDescent

/- Applications of continued fractions to maximal odd alternating pieces.
   Uses the actual-path machinery of Pantone, Jung and Bucciotti. -/
namespace Descent
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
set_option maxHeartbeats 1800000

def Fits (b R : ℕ) (x : List ℕ) :=
  ∃ i, 1 ≤ i ∧ i ≤ R-3 ∧ x = piece b i

def unit (R : ℕ) (x : List ℕ) : Step := (1, R-3-(x.length/2+1))

def rate (R : ℕ) (w : ℚ) : ℚ := ((2*R-7:ℕ):ℚ) - w
def extra (w : ℚ) : ℚ := 14+3*w

def Core (b R : ℕ) (w : ℚ) (ls : List ℕ) : Prop :=
  ∀ (pre post : List ℕ) (xs : List (List ℕ)),
  ls = pre ++ xs.flatten ++ post → post ≠ [] →
  (∀ x∈xs, Fits b R x) →
  (xs.flatten.length:ℚ) ≤ rate R w*xs.length + 2+w

theorem lengths {b R : ℕ} (hr : 12 ≤ R)
    (xs : List (List ℕ)) (h : ∀ x∈xs, Fits b R x) :
    xs.flatten.length + 2*second (xs.map (unit R)) = (2*R-7)*xs.length := by
  induction xs with
  | nil => simp [second]
  | cons x xs ih =>
    have hh := ih (fun y hy => h _ (by simp [hy]))
    obtain ⟨i,hi,hi',rfl⟩ := h x (by simp)
    simp only [List.flatten_cons, List.length_append,List.map_cons, List.length_cons,
      second, List.sum_cons, unit, piece_length b i hi,Nat.mul_add,Nat.mul_one] at hh ⊢
    omega

section
variable (s b R : ℕ) (hs : 7 ≤ s)
local notation "G" => cellG s hs
local notation "H" => cellRho s hs
local notation "A" => (H * G^(b-1))
local notation "B" => (H * G^b)
local notation "N" => cellNormalization s hs
local notation "X" => cellNormalization s hs (cells b (R-3))
local notation "Y" => ((B*A)⁻¹)

private theorem normalize (hb : 2≤b) {x : List ℕ} (h : Fits b R x) :
    N (completedChains x) = move X Y (unit R x) := by
  obtain ⟨i,hi,hi',rfl⟩ := h
  have he : (piece b i).length/2+1=i := by rw [piece_length b i hi]; omega
  change N (cells b i) = X ^ 1 * Y ^ (R-3-((piece b i).length/2+1))
  rw [he,pow_one,Flank.normal_piece _ _ _ hs hb,Flank.normal_piece _ _ _ hs hb]
  rw [inv_pow, eq_mul_inv_iff_mul_eq, mul_assoc, ← pow_add,
      show i-1+(R-3-i) = R-3-1 by omega]

private theorem normalize_list (hb : 2≤b) (xs : List (List ℕ)) (h : ∀ x∈xs, Fits b R x) :
    N (completedChains xs.flatten) =
      (((xs.map (unit R)).reverse).map (move X Y)).prod := by
  induction xs with
  | nil => simp [completedChains]
  | cons x xs ih =>
    rw [List.flatten_cons,completedChains_append,cellNormalization_append,
      normalize s b R hs hb (h x (by simp)),ih (fun y hy => h y (by simp [hy]))]
    simp

theorem clean_core (hb : 2≤b) {hk : 7 ≤ s+1} {p : OverlapPath (s+1)}
    {hp : IsBlockAligned p} (segment : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} (Hreal : RealizesChains (s-2) ls segment.deficitString)
    (xs : List (List ℕ)) (he : ls = pre ++ xs.flatten ++ post)
    (hn : post ≠ []) (h : ∀ x∈xs, Fits b R x) :
    Clear ((xs.map (unit R)).reverse.map (move X Y)) := by
  rw [← List.map_reverse,List.map_map]
  intro l m r hf hne hit
  obtain ⟨u,v,hu,hp',_⟩ := List.map_eq_append_iff.mp hf
  obtain ⟨a,d,ha,_,hd⟩ := List.map_eq_append_iff.mp hp'
  have hx : xs = v.reverse ++ d.reverse ++ a.reverse := by
    simpa [ha,List.append_assoc] using congrArg List.reverse hu
  have hd' : ∀ x∈d.reverse, Fits b R x :=
    fun x hdx => h x (by rw [hx]; simp [hdx])
  have hdn : d.reverse.flatten ≠ [] := by
    have h0 : d.reverse ≠ [] := by
      intro hw
      have hem := List.reverse_eq_nil_iff.mp hw
      simp [← hd, hem] at hne
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h0
    obtain ⟨i,_,_,hzi⟩ := hd' z hz
    exact List.flatten_ne_nil_iff.mpr ⟨z,hz,hzi ▸ piece_ne_nil b i⟩
  have ht : N (completedChains d.reverse.flatten) = 1 := by
    rw [normalize_list s b R hs hb _ hd']
    simp only [List.map_reverse, List.reverse_reverse, List.map_map, hd, hit]
  have hh : ls = (pre++v.reverse.flatten) ++ d.reverse.flatten ++
      (a.reverse.flatten++post) := by simp [he,hx,List.append_assoc]
  apply actual_identity_cell_avoidance s hs p hp segment _
    (by simp [completedChains_eq _ hdn]) ht
  apply Hreal
  rw [hh]
  exact completedChains_factor _ _ _ hdn (by simp [hn])

theorem actual_core (hb : 2≤b) (hR : 12 ≤ R) (n r : ℕ) (hr : 5≤r)
    (hX : X^r=1) (hY : (B*A)^R=1) {hk : 7 ≤ s+1} {p : OverlapPath (s+1)}
    {hp : IsBlockAligned p} (segment : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (hreal : RealizesChains (s-2) ls segment.deficitString) :
    Core b R (2/ratio n r R) ls := by
  intro pre post xs he hn hf
  have hc := clean_core s b R hs hb segment hreal xs he hn hf
  let a := ratio n r R
  have ha : 0 < a := by
    have h := (ratio_lower n r R (by omega) (by omega)).2
    dsimp [a]; linarith
  have hg : Good (xs.map (unit R)).reverse := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    simp [unit]
  have hw := walk n r R (by omega) (by omega) X Y hX (by rw [inv_pow,hY,inv_one]) _ hg hc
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
end Descent
#print axioms Descent.actual_core
