import FlankBound

/- A descent inequality for products in an arbitrary group.
No return is allowed at syllable boundaries. No statement is assumed about
the intermediate powers within a syllable. -/
namespace Descent
set_option maxHeartbeats 2000000
variable {G : Type} [Group G]
abbrev Step := ℕ × ℕ
def first (w : List Step) := (w.map Prod.fst).sum
def second (w : List Step) := (w.map Prod.snd).sum
def Good (w : List Step) := ∀ z ∈ w, 1 ≤ z.1 ∧ 2*(z.1-1) ≤ z.2
def move (X Y : G) (z : Step) := X^z.1 * Y^z.2

def Clear (l : List G) : Prop :=
  ∀ p m q, l = p ++ m ++ q → m ≠ [] → m.prod ≠ 1

theorem Clear.tail {a b : List G} (h : Clear (a++b)) : Clear b := by
  intro p m q he
  exact h (a++p) m q (by simp [he,List.append_assoc])

theorem Clear.flip {l : List G} (h : Clear l) :
    Clear (l.map (fun x => x⁻¹)).reverse := by
  intro p m q he hn hp
  let f (s : List G) := (s.map (fun x => x⁻¹)).reverse
  have he' : l = f q ++ f m ++ f p := by
    have hc := congrArg f he
    simpa [f,List.map_reverse,List.map_map,Function.comp_def,List.append_assoc] using hc
  apply h _ _ _ he' (by simpa [f])
  unfold f
  rw [← List.prod_inv_reverse,hp,inv_one]

theorem Clear.chunks {xs : List (List G)} {tail : List G}
    (h : Clear (xs.flatten ++ tail)) (hne : ∀ l ∈ xs, l ≠ []) :
    Clear (xs.map List.prod) := by
  intro p m q he hn hp
  obtain ⟨u,v,hu,hp',hm⟩ := List.map_eq_append_iff.mp he
  obtain ⟨a,b,ha,ha',hb⟩ := List.map_eq_append_iff.mp hp'
  have hbn : b ≠ [] := by intro h0; simp [← hb,h0] at hn
  have hf : b.flatten ≠ [] := by
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil b hbn
    exact List.flatten_ne_nil_iff.mpr ⟨z,hz,hne z (by simp [hu,ha,hz])⟩
  apply h a.flatten b.flatten (v.flatten ++ tail) (by simp [hu,ha,List.append_assoc]) hf
  rw [List.prod_flatten,hb,hp]

private theorem short {X : G} {k r : ℕ} {l : List G} (hr : 3≤r) (hx : X^r=1)
    (hc : Clear (List.replicate k X ++ l)) : k<r := by
  by_contra! he
  apply hc [] (List.replicate r X) (List.replicate (k-r) X ++ l)
  · rw [List.nil_append,← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le he]
  · intro h; have := congrArg List.length h; simp at this; omega
  · exact (List.prod_replicate r X).trans hx

private theorem pack (X Y : G) (r : ℕ) (hr : 3 ≤ r) (hx : X^r=1)
    (w : List Step) (k : ℕ) (hg : Good w)
    (hc : Clear (List.replicate k X ++ w.map (move X Y))) :
    ∃ (u : List Step) (gs : List (List G)) (j : ℕ),
      j<r ∧ Good u ∧ first u = second w ∧
      k + first w + second u = r * second w + j ∧
      (∀ g ∈ gs, g ≠ []) ∧
      List.replicate k X ++ w.map (move X Y) = gs.flatten ++ List.replicate j X ∧
      gs.map List.prod = u.map (fun z => (X^z.2)⁻¹*Y^z.1) := by
  induction w generalizing k with
  | nil =>
    refine ⟨[], [], k, short hr hx hc, ?_⟩
    simp [Good,first,second]
  | cons a w ih =>
    obtain ⟨ha,hb⟩ := hg a (by simp)
    have hgt : Good w := fun z hz => hg z (by simp [hz])
    have hk := short hr hx hc
    by_cases hz : a.2=0
    · have ha' : a.1=1 := by omega
      have he : List.replicate k X ++ (a::w).map (move X Y) =
          List.replicate (k+1) X ++ w.map (move X Y) := by
        rw [List.replicate_add]
        simp [move,ha',hz,List.append_assoc]
      rw [he] at hc ⊢
      obtain ⟨u,gs,j,hj,hu,h1,h2,hn,hf,hm⟩ := ih (k+1) hgt hc
      refine ⟨u,gs,j,hj,hu,?_,?_,hn,hf,hm⟩
      · simpa [second,hz] using h1
      · simp [first,second,hz,ha'] at h2 ⊢
        omega
    · let e := r*a.2-(k+a.1)
      have ht := Nat.mul_le_mul_left r (by omega : 1 ≤ a.2)
      have hpow := Nat.mul_le_mul_right (a.2-1) hr
      rw [Nat.mul_sub r a.2 1,Nat.mul_one] at hpow
      simp only [Nat.mul_one] at ht
      have he : 2*(a.2-1) ≤ e := by dsimp [e]; omega
      have heq : k+a.1+e = r*a.2 := by dsimp [e]; omega
      let g := List.replicate k X ++ [move X Y a]
      have hh : List.replicate k X ++ (a::w).map (move X Y) = g ++ w.map (move X Y) := by
        simp [g,List.append_assoc]
      rw [hh] at hc ⊢
      have hct : Clear (List.replicate 0 X ++ w.map (move X Y)) := by simpa using hc.tail
      obtain ⟨u,gs,j,hj,hu,h1,h2,hn,hf,hm⟩ := ih 0 hgt hct
      simp only [List.replicate_zero,List.nil_append] at hf
      have hprod : g.prod = (X^e)⁻¹ * Y^a.2 := by
        have hpower : X^(k+a.1) = (X^e)⁻¹ := by
          apply eq_inv_iff_mul_eq_one.mpr
          rw [← pow_add,heq,pow_mul,hx,one_pow]
        simp only [g,List.prod_append,List.prod_replicate,List.prod_singleton,move,
          ← mul_assoc,← pow_add,hpower]
      refine ⟨(a.2,e)::u,g::gs,j,hj,?_,?_,?_,?_,?_,?_⟩
      · intro z hz'
        rcases List.mem_cons.mp hz' with rfl|hh'
        · exact ⟨by simp; omega,he⟩
        · exact hu _ hh'
      · simpa [first,second] using congrArg (a.2+·) h1
      · simp [first,second,Nat.mul_add] at h2 ⊢
        omega
      · intro z hz'
        rcases List.mem_cons.mp hz' with rfl|hh'
        · simp [g]
        · exact hn _ hh'
      · rw [hf]; simp [List.append_assoc]
      · simp [hprod,hm]


/-- A finite negative continued fraction with alternating entries. -/
def ratio : ℕ → ℕ → ℕ → ℚ
  | 0, r, _ => r
  | n+1, r, q => (r:ℚ) - 1/ratio n q r

theorem ratio_lower (n r q : ℕ) (hr : 3≤r) (hq : 3≤q) :
    (r:ℚ)-1 ≤ ratio n r q ∧ 2 ≤ ratio n r q := by
  have h : (3:ℚ) ≤ r := by exact_mod_cast hr
  induction n generalizing r q with
  | zero => simp only [ratio]; constructor <;> linarith
  | succ n ih =>
    have hh := ih q r hq hr (by exact_mod_cast hq)
    have ht : 1/ratio n q r ≤ 1 := (div_le_one (by linarith [hh.2])).2 (by linarith [hh.2])
    rw [ratio]
    constructor <;> linarith

/-- No identity on any nonempty consecutive set of complete steps.
The descent alternates the two exponents and is uniform in its depth. -/
theorem walk (n r q : ℕ) (hr : 3≤r) (hq : 3≤q) (X Y : G)
    (hx : X^r=1) (hy : Y^q=1) (w : List Step)
    (hg : Good w) (hc : Clear (w.map (move X Y))) :
    (first w : ℚ) ≤ ratio n r q * ((second w : ℚ)+1) + 1 := by
  induction n generalizing r q X Y w with
  | zero =>
    obtain ⟨u,_,j,hj,_,_,hm,_⟩ := pack X Y r hr hx w 0 hg (by simpa)
    have h : first w ≤ r*second w+r := by omega
    have h' : (first w:ℚ) ≤ (r:ℚ)*(second w:ℚ)+r := by exact_mod_cast h
    rw [ratio]; linarith
  | succ n ih =>
    obtain ⟨u,gs,j,hj,hg',hf,hm,hn,ht,he⟩ := pack X Y r hr hx w 0 hg (by simpa)
    simp only [List.replicate_zero,List.nil_append] at ht
    have hseg : Clear (gs.flatten ++ List.replicate j X) := ht ▸ hc
    have h1 := (hseg.chunks hn).flip
    rw [he] at h1
    have h2 : Clear (u.reverse.map (move Y⁻¹ X)) := by
      simpa [show move Y⁻¹ X = fun z : Step => (Y⁻¹)^z.1 * X^z.2 from rfl, List.map_reverse, List.map_map,Function.comp_def,move,mul_inv_rev,inv_pow] using h1
    have hg2 : Good u.reverse := by simpa [Good] using hg'
    have hrec := ih q r hq hr Y⁻¹ X (by rw [inv_pow,hy,inv_one]) hx u.reverse hg2 h2
    have fer : first u.reverse = second w := by simpa [first,List.map_reverse] using hf
    have ser : second u.reverse = second u := by simp [second,List.map_reverse]
    rw [fer,ser] at hrec
    have hjq : (j:ℚ)+1 ≤ r := by exact_mod_cast (show j+1≤r by omega)
    have hmq : (first w:ℚ)+second u = (r:ℚ)*second w +j := by
      simp only [Nat.zero_add] at hm
      exact_mod_cast hm
    have hl := (ratio_lower n q r hq hr).2
    rw [ratio]
    apply le_of_mul_le_mul_left _ (show 0<ratio n q r by linarith)
    have hc1 : ratio n q r * (1/ratio n q r) = 1 := by field_simp
    have hc2 := congrArg (fun x : ℚ => x*((second w:ℚ)+1)) hc1
    have heq := congrArg (fun x : ℚ => ratio n q r*x) hmq
    have hbd := mul_le_mul_of_nonneg_left hjq (show 0≤ratio n q r by linarith)
    linarith only [hc2,hrec,heq,hbd,hl]

end Descent
#print axioms Descent.walk

