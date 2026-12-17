import FlankBound
import PaidBranchFinish

/- Integer improvement, including both ceiling errors. The induction
   for factorial growth is adapted from J. Jung, StrictCompare.lean. -/
namespace Flank
open SuperpermutationLowerBound.ChainReturns
set_option maxHeartbeats 1400000

private theorem growth (s : ℕ) (hs : 15 ≤ s) : 2*s^10 ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 4*(s+1) ≤ 5*s by omega) 10
    rw [mul_pow,mul_pow] at h
    norm_num at h
    have h16 : (s+1)^10 ≤ 16*s^10 := by omega
    have hm := Nat.mul_le_mul_left (2*s^10) (show 16 ≤ s+1 by omega)
    rw [Nat.factorial_succ]
    calc
      _ ≤ (s+1)*(2*s^10) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ ih

private def baseDen (s t : ℚ) := (s^2-2*s-2)*t-2*s
private def principal (s F t : ℚ) := (((s-2)*t-2)*F)/baseDen s t
private def fee (s p t : ℚ) := (2*(s-1)*t+4*p)/baseDen s t

private theorem den_range {s t : ℚ} (hs : 18 ≤ s) (ht : 1 ≤ t) (hu : t ≤ 4*s/3) :
    0 < baseDen s t ∧ baseDen s t ≤ 4*s^3/3 := by
  have h : 0 ≤ s^2-2*s-2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left ht h
  have h2 := mul_le_mul (show s^2-2*s-2 ≤ s^2 by linarith) hu
    (show 0≤t by linarith) (sq_nonneg s)
  unfold baseDen
  constructor <;> nlinarith

private theorem main_gain {s F t u X Y Z : ℚ} (hs : 18 ≤ s) (hf : 0 < F)
    (ht : 1 ≤ t) (htu : t ≤ 4*s/3) (hu : 1 ≤ u) (huu : u ≤ 4*s/3)
    (hy : 0 < Y) (hd : Y + 2 ≤ X) (hx : X ≤ 2*Z)
    (hdiff : t-u = 1/Y-1/X) :
    (9/8)*F/(Z^2*s^6) ≤ principal s F u - principal s F t := by
  have hz : 0<Z := by linarith
  have hsp : 0<s := by linarith
  have hxp : 0<X := by linarith
  have dt := den_range hs ht htu
  have du := den_range hs hu huu
  let V := (X*Y)*(baseDen s u * baseDen s t)
  have hv : 0 < V := mul_pos (mul_pos hxp hy) (mul_pos du.1 dt.1)
  have hxy : X*Y ≤ 4*Z^2 := by
    have hh := mul_le_mul hx (show Y ≤ 2*Z by linarith) hy.le (by positivity)
    linarith
  have hprod := mul_le_mul du.2 dt.2 dt.1.le (by positivity)
  have hvu : V ≤ 64*(Z^2*s^6)/9 := by
    have h := mul_le_mul hxy hprod (mul_nonneg du.1.le dt.1.le) (by positivity)
    dsimp [V]
    linarith
  have eq : principal s F u - principal s F t = 4*F*(X-Y)/V := by
    have ee : (((s-2)*u-2)*F)*baseDen s t - (((s-2)*t-2)*F)*baseDen s u =
        4*F*(t-u) := by unfold baseDen; ring
    have hh : X*Y * (t-u) = X-Y := by rw [hdiff]; field_simp
    unfold principal
    rw [div_sub_div _ _ du.1.ne' dt.1.ne', mul_comm (baseDen s u) (((s-2)*t-2)*F), ee]
    dsimp only [V]
    rw [show 4*F*(X-Y) = (X*Y)*(4*F*(t-u)) by rw [← hh]; ring]
    exact (mul_div_mul_left _ _ (mul_pos hxp hy).ne').symm
  rw [eq]
  apply (div_le_div_iff₀ (by positivity) hv).2
  have h₁ := mul_le_mul_of_nonneg_left hvu (show 0 ≤ (9/8)*F by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 2 ≤ X-Y by linarith)
    (show 0 ≤ 4*F*(Z^2*s^6) by positivity)
  linarith

private theorem rounding {s F p t : ℚ} (hs : 18 ≤ s) (hf : 0<F) (ht : 1≤t)
    (hu : t≤4*s/3) (hp : 0≤p) (hpt : p ≤ t) :
    principal s F t - 1 ≤ (⌈principal s F t - fee s p t⌉₊:ℚ) ∧
    (⌈principal s F t - fee s p t⌉₊:ℚ) ≤ principal s F t + 1 := by
  have hd := (den_range hs ht hu).1
  have hpos : 0 ≤ principal s F t := by
    exact div_nonneg (mul_nonneg (by nlinarith) hf.le) hd.le
  have hlo : 0 ≤ fee s p t := by
    unfold fee
    exact div_nonneg (by nlinarith) hd.le
  have hhi : fee s p t ≤ 1 := by
    apply (div_le_one hd).2
    have hn := mul_le_mul_of_nonneg_right
      (show 2*s ≤ s^2-4*s-4 by nlinarith) (show 0≤t by linarith)
    unfold baseDen
    nlinarith
  constructor
  · linarith [Nat.le_ceil (principal s F t - fee s p t)]
  · have h := Nat.ceil_mono (show principal s F t - fee s p t ≤ principal s F t by linarith)
    have h' : (⌈principal s F t-fee s p t⌉₊:ℚ) ≤ (⌈principal s F t⌉₊:ℚ) := by exact_mod_cast h
    exact h'.trans (Nat.ceil_lt_add_one hpos).le

private theorem normalized (s : ℕ) (p t : ℚ) :
    (lam s t*(s.factorial:ℚ)-intercept s p t)/((s:ℚ)*lam s t-2*t) =
      principal s s.factorial t - fee s p t := by
  unfold principal fee
  rw [← sub_div]
  congr 1
  · unfold lam intercept; ring
  · unfold lam baseDen; ring

theorem compare_generic (s : ℕ) (hs : 18≤s) (p t q u X Y Z : ℚ)
    (hp : 0≤p) (hpt : p≤t) (ht : 1 ≤ t) (htu : t ≤ 4*s/3)
    (hq : 0≤q) (hqu : q≤u) (hu : 1 ≤ u) (huu : u ≤ 4*s/3)
    (hy : 0 < Y) (hd : Y + 2 ≤ X) (hx : X ≤ 2*Z) (hz : 4*Z ≤ (s:ℚ)^2)
    (hdiff : t-u = 1/Y-1/X) :
    (bound (s+1) p t : ℚ) + (s.factorial:ℚ)/(Z^2*(s:ℚ)^6) ≤ (bound (s+1) q u : ℚ) := by
  have hs' : (18:ℚ) ≤ s := by exact_mod_cast hs
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hf' : 2*(s:ℚ)^10 ≤ s.factorial := by exact_mod_cast growth s (by omega)
  have hsp : (0:ℚ) < s := by linarith
  have hpz : 0 < Z := by linarith
  have hg : 16 ≤ (s.factorial:ℚ)/(Z^2*(s:ℚ)^6) := by
    apply (le_div_iff₀ (by positivity)).2
    have h1 := mul_self_le_mul_self (by positivity) hz
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℚ) ≤ (s:ℚ)^6 by positivity)
    linarith
  have h := main_gain hs' hf ht htu hu huu hy hd hx hdiff
  have old := (rounding hs' hf ht htu hp hpt).2
  have new := (rounding hs' hf hu huu hq hqu).1
  unfold bound
  simp only [Nat.add_sub_cancel,normalized,Nat.cast_add]
  rw [mul_div_assoc (9/8:ℚ)] at h
  linarith

/-- Compare with the older formula for *any* valid repetition cap r.
    In particular this covers the noncomputable order in Bucciotti's formula. -/
theorem scaled_improvement (m r : ℕ) (hm : 6≤m) (hr : 2≤r) :
    let R := GeneralAlt.publicReturn m
    let b := 2*m-1
    (bound (3*m+1) (PaidMotif.priceP b R r) (PaidMotif.priceT b R r) : ℚ) +
      ((3*m).factorial:ℚ)/((R:ℚ)^2*((3*m:ℕ):ℚ)^6) ≤ (lower m:ℚ) := by
  intro R b
  let K := creditSize R
  let D := width R
  let X := PaidMotif.C R r/(r:ℚ)
  have hR : 6 ≤ R := order_ge m hm
  have hR' : (6:ℚ) ≤ R := by exact_mod_cast hR
  have hrc : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hK : 3 ≤ K := by unfold K creditSize; split <;> omega
  have hd : 2+2*K ≤ D := (budget R hR).cheap
  have hD : (0:ℚ) < D := by exact_mod_cast (show 0<D by omega)
  have hD' : (D:ℚ)+4 ≤ 2*R := by
    exact_mod_cast (show D+4 ≤ 2*R by change 2*R-1-K+4 ≤ 2*R; omega)
  have ex : X = 2*(R:ℚ)-1-2/(r:ℚ) := by
    have hc : ((2*R-1:ℕ):ℚ) = 2*(R:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*R)]; push_cast; rfl
    dsimp [X,PaidMotif.C]
    rw [hc,sub_div,mul_div_cancel_left₀ _ (by linarith : (r:ℚ) ≠ 0)]
  have hx : (D:ℚ)+2 ≤ X := by
    have he : 2/(r:ℚ) ≤ 1 := (div_le_one (by linarith : (0:ℚ) < r)).2 hrc
    linarith
  have hmax : 4*(R:ℚ) ≤ ((3*m:ℕ):ℚ)^2 := by
    exact_mod_cast (show 4*R ≤ (3*m)^2 from
      SuperpermutationBounds.ChainReturns.returnZero_quadratic (by omega))
  have hu : X ≤ 2*(R:ℚ) := by
    have : 0 ≤ 2/(r:ℚ) := by positivity
    linarith
  have eb : (b:ℚ) = 2*(m:ℚ)-1 := by
    dsimp [b]
    rw [Nat.cast_sub (by omega : 1≤2*m)]; push_cast; rfl
  have hb : (11:ℚ) ≤ b := by exact_mod_cast (show 11≤b by dsimp [b]; omega)
  obtain ⟨p0,p1,t0,_⟩ := PaidMotif.params_bounds b R r (by omega) hr
  obtain ⟨q0,q1,u0,_⟩ := params b D K hd
  have et : PaidMotif.priceT b R r = 2*(b:ℚ)-1-1/X := by
    simp [PaidMotif.priceT,X,div_div_eq_mul_div]
  have eu : slope b D = 2*(b:ℚ)-1-1/(D:ℚ) := rfl
  have hp : 0 ≤ 1/X := by have hh : 0 < X := by linarith
                          positivity
  have hp' : 0 ≤ 1/(D:ℚ) := by positivity
  have ns : ((3*m:ℕ):ℚ) = 3*(m:ℚ) := by push_cast; rfl
  exact compare_generic (3*m) (by omega) _ _ (interceptPrice b D K) (slope b D) X (D:ℚ) (R:ℚ)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    hD hx hu hmax (by linarith)


theorem improvement (m r : ℕ) (hm : 6≤m) (hr : 2≤r) :
    let R := GeneralAlt.publicReturn m
    let b := 2*m-1
    (bound (3*m+1) (PaidMotif.priceP b R r) (PaidMotif.priceT b R r) : ℚ) +
      16*((3*m).factorial:ℚ)/((3*m:ℕ):ℚ)^10 ≤ (lower m:ℚ) := by
  intro R b
  let s := 3*m
  have hn : (0:ℚ) < s := by exact_mod_cast (show 0<s by dsimp [s]; omega)
  have hrn : 0 < (R:ℚ) := by
    exact_mod_cast (show 0 < R by have : 6≤R := order_ge m hm; omega)
  have hmax : 4*(R:ℚ) ≤ (s:ℚ)^2 := by
    exact_mod_cast (show 4*R ≤ s^2 from
      SuperpermutationBounds.ChainReturns.returnZero_quadratic (by omega))
  refine le_trans (add_le_add_right ?_ _) (scaled_improvement m r hm hr)
  change 16*(s.factorial:ℚ)/(s:ℚ)^10 ≤ (s.factorial:ℚ)/((R:ℚ)^2*(s:ℚ)^6)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_self_le_mul_self (by positivity) hmax
  have h' := mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ (s:ℚ)^6*(s.factorial:ℚ) by positivity)
  linarith

end Flank
#print axioms Flank.scaled_improvement
#print axioms Flank.improvement
