import ReturnBound

/- A sharp bound for sequences in any group with prescribed periods.
   A prefix with product Y^a or X⁻¹ Y^a records the last light block
   together with the full blocks after it. -/
namespace Descent
set_option maxHeartbeats 1600000
variable {G : Type} [Group G]

private theorem heavy_cost (q a y d : ℕ) (hq : 3≤q) (ha : a≤q) (hy : 1≤y)
    (hd : 2≤d) (hdy : 2*(y-1)≤d) (hsp : a=q → y=2 → 3≤d) :
    a+y ≤ (q-1)*d := by
  by_cases hd' : d=2
  · rw [hd',Nat.mul_two]; omega
  have h := Nat.mul_le_mul_left (q-1) (show 3≤d by omega)
  have h' := Nat.mul_le_mul_right (d-3) (show 2≤q-1 by omega)
  have he : (q-1)*d = (q-1)*3+(q-1)*(d-3) := by rw [← Nat.mul_add]; congr; omega
  omega

private theorem limits (r q : ℕ) (hr : 3≤r) (hq : 3≤q) (X Y : G)
    (hx : X^r=1) (hy : Y^q=1)
    (w : List Step) (p : List G) (a k : ℕ)
    (ha : a≤q) (he : p=[] → a=0)
    (hp : p.prod=Y^a ∨ p.prod=X⁻¹*Y^a)
    (hc : Clear (p ++ List.replicate k X ++ w.map (move X Y))) :
    k<r ∧ (a=q → k=0) := by
    have hk : k<r := by
      by_contra! h
      apply hc p (List.replicate r X) (List.replicate (k-r) X ++ w.map (move X Y))
      · rw [List.append_assoc, List.append_assoc p (List.replicate r X),← List.append_assoc (List.replicate r X),
            ← List.replicate_add, Nat.add_sub_of_le h]
      · intro h0; have := congrArg List.length h0; simp at this; omega
      · rw [List.prod_replicate,hx]
    have hit : a=q → k=0 := by
      intro h
      subst a
      rcases hp with hp|hp
      · exfalso
        apply hc [] p (List.replicate k X ++ w.map (move X Y)) (by simp)
        · intro h; specialize he h; omega
        · rw [hp,hy]
      · cases k with
        | zero => rfl
        | succ k =>
          exfalso
          apply hc [] (p++[X]) (List.replicate k X ++ w.map (move X Y))
          · simp [List.replicate_succ]
          · simp
          · simp [hp,hy]
    exact ⟨hk,hit⟩

private theorem scan (r q : ℕ) (hr : 3≤r) (hq : 3≤q) (X Y : G)
    (hx : X^r=1) (hy : Y^q=1)
    (w : List Step) (p : List G) (a k : ℕ)
    (ha : a≤q) (he : p=[] → a=0)
    (hp : p.prod=Y^a ∨ p.prod=X⁻¹*Y^a)
    (hg : Good w) (hc : Clear (p ++ List.replicate k X ++ w.map (move X Y))) :
    a + second w + (q-1)*(k + first w) ≤ (q-1)*(r*(second w + 1)) := by
  induction w generalizing p a k with
  | nil =>
    obtain ⟨hk,hit⟩ := limits r q hr hq X Y hx hy [] p a k ha he hp hc
    simp [first,second]
    by_cases hh : a=q
    · rw [hit hh, Nat.mul_zero, Nat.add_zero]
      have h := Nat.mul_le_mul_left (q-1) hr
      omega
    · have h := Nat.mul_le_mul_left (q-1) (show k+1≤r by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
  | cons z w ih =>
    obtain ⟨hk,hit⟩ := limits r q hr hq X Y hx hy (z::w) p a k ha he hp hc
    obtain ⟨h1,h2⟩ := hg z (by simp)
    have ht : Good w := fun t h => hg t (by simp [h])
    by_cases hz : z.2=0
    · have h1' : z.1=1 := by omega
      have hi := ih p a (k+1) ha he hp ht (by
        rw [List.replicate_add]
        simpa [move,h1',hz,List.append_assoc] using hc)
      simpa [first,second,hz,h1',Nat.add_assoc] using hi
    let u := List.replicate k X ++ [move X Y z]
    have hu : u.prod = X^(k+z.1)*Y^z.2 := by
      simp [u,move,List.prod_replicate,pow_add,mul_assoc]
    have hcu : Clear (p++u++w.map (move X Y)) := by simpa [u,List.append_assoc] using hc
    have hct : Clear (u++w.map (move X Y)) := by rw [List.append_assoc] at hcu; exact hcu.tail
    let d := r*z.2-(k+z.1)
    have hb := Nat.mul_le_mul_right (z.2-1) hr
    rw [Nat.mul_sub r z.2 1,Nat.mul_one] at hb
    have hle := Nat.mul_le_mul_left r (by omega : 1≤z.2)
    rw [Nat.mul_one] at hle
    have heq : k+z.1+d=r*z.2 := by dsimp [d]; omega
    have hd : 2*(z.2-1)≤d := by dsimp [d]; omega
    have hnext : ∃ a', a+z.2 ≤ a'+(q-1)*d ∧
        a'+second w+(q-1)*first w ≤ (q-1)*(r*(second w+1)) := by
      by_cases hd0 : d=0
      · have hy1 : z.2=1 := by omega
        rw [hy1, Nat.mul_one] at heq
        have hk1 : k+z.1=r := by omega
        rw [hk1,hx,one_mul,hy1,pow_one] at hu
        have hp' : (p++u).prod = Y^(a+1) ∨ (p++u).prod=X⁻¹*Y^(a+1) := by
          rw [List.prod_append, hu,pow_succ]
          rcases hp with h|h
          · exact Or.inl (by rw [h])
          · exact Or.inr (by rw [h, mul_assoc])
        have hi := ih (p++u) (a+1) 0 (by omega) (by simp [u]) hp' ht (by simpa using hcu)
        exact ⟨a+1,by simp [hd0,hy1],by simpa using hi⟩
      by_cases hd1 : d=1
      · have hy1 : z.2=1 := by omega
        rw [hy1,Nat.mul_one,hd1] at heq
        have hl : X^(k+z.1)=X⁻¹ := by
          apply eq_inv_iff_mul_eq_one.mpr
          rw [← pow_succ,heq,hx]
        rw [hl,hy1] at hu
        have hi := ih u 1 0 (by omega) (by simp [u]) (Or.inr hu) ht (by simpa using hct)
        exact ⟨1,by rw [hd1,Nat.mul_one]; omega,by simpa using hi⟩
      have hcst := heavy_cost q a z.2 d hq ha (by omega) (by omega) hd (by
        intro ha' hh
        rw [hit ha',hh,Nat.mul_two] at heq
        omega)
      have hi := ih [] 0 0 (by omega) (by simp) (by simp) ht (by simpa using hct.tail)
      exact ⟨0,by simpa using hcst,by simpa using hi⟩
    obtain ⟨a',hcost,hrec⟩ := hnext
    have eq := congrArg (fun v => (q-1)*v) heq
    change (q-1)*(k+z.1+d)=(q-1)*(r*z.2) at eq
    rw [Nat.mul_add] at eq
    have hf : first (z::w) = z.1+first w := by simp [first]
    have hs : second (z::w) = z.2+second w := by simp [second]
    rw [hf,hs,← Nat.add_assoc k, Nat.mul_add, Nat.add_assoc z.2, Nat.mul_add r, Nat.mul_add (q-1) (r*z.2)]
    omega

/-- Sharp integer inequality for products in arbitrary groups. -/
theorem window (r q : ℕ) (hr : 3≤r) (hq : 3≤q) (X Y : G)
    (hx : X^r=1) (hy : Y^q=1) (w : List Step)
    (hg : Good w) (hc : Clear (w.map (move X Y))) :
    second w + (q-1)*first w ≤ (q-1)*(r*(second w+1)) := by
  simpa using scan r q hr hq X Y hx hy w [] 0 0 (by omega) (by simp) (by simp) hg (by simpa)

end Descent
#print axioms Descent.window
