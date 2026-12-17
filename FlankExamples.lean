import FlankCompare
namespace Flank
open SuperpermutationLowerBound.ChainReturns
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem at19 : lower 6 = 128405663872114846 := by
  have hR : GeneralAlt.publicReturn 6 = 65 := by decide +kernel
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,interceptPrice,slope,width,creditSize,Nat.factorial]
  have h : ⌈(65729969649856488509/183506:ℚ)⌉₊ = 358189757554830 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem previous19 : bound 19 (PaidMotif.priceP 11 65 2) (PaidMotif.priceT 11 65 2) = 128405663871886476 := by
  norm_num [bound,lam,intercept,PaidMotif.priceP,PaidMotif.priceT,PaidMotif.C,PaidMotif.E,Nat.factorial]
  have h : ⌈(136805921343995855119/381937:ℚ)⌉₊ = 358189757326460 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum19 (w : Almanac.Word 19) (hw : Almanac.IsSuperpermutation 19 w) :
    128405663872114846 ≤ w.length := at19 ▸ word_lower 6 (by decide) w hw

theorem at22 : lower 7 = 1177536880740074185137 := by
  have hR : GeneralAlt.publicReturn 7 = 6 := by decide +kernel
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,interceptPrice,slope,width,creditSize,Nat.factorial]
  have h : ⌈(192357397276486041591562/78667:ℚ)⌉₊ = 2445210790757065118 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem previous22 : bound 22 (PaidMotif.priceP 13 6 2) (PaidMotif.priceT 13 6 2) = 1177536880687290392924 := by
  norm_num [bound,lam,intercept,PaidMotif.priceP,PaidMotif.priceT,PaidMotif.C,PaidMotif.E,Nat.factorial]
  have h : ⌈(240689428570923171829456/98433:ℚ)⌉₊ = 2445210737973272905 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum22 (w : Almanac.Word 22) (hw : Almanac.IsSuperpermutation 22 w) :
    1177536880740074185137 ≤ w.length := at22 ▸ word_lower 7 (by decide) w hw

theorem at25 : lower 8 = 16157609068779139882169196 := by
  have hR : GeneralAlt.publicReturn 8 = 119 := by decide +kernel
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,interceptPrice,slope,width,creditSize,Nat.factorial]
  have h : ⌈(4557007376210123710267375831/175603:ℚ)⌉₊ = 25950623714914458809174 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem previous25 : bound 25 (PaidMotif.priceP 15 119 2) (PaidMotif.priceT 15 119 2) = 16157609068778155167492001 := by
  norm_num [bound,lam,intercept,PaidMotif.priceP,PaidMotif.priceT,PaidMotif.C,PaidMotif.E,Nat.factorial]
  have h : ⌈(46556586720857087811256154821/1794045:ℚ)⌉₊ = 25950623713929744131979 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum25 (w : Almanac.Word 25) (hw : Almanac.IsSuperpermutation 25 w) :
    16157609068779139882169196 ≤ w.length := at25 ▸ word_lower 8 (by decide) w hw

theorem at28 : lower 9 = 316181706933664744174974687954 := by
  have hR : GeneralAlt.publicReturn 9 = 92 := by decide +kernel
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,interceptPrice,slope,width,creditSize,Nat.factorial]
  have h : ⌈(792960139987815659403608063841598/1960381:ℚ)⌉₊ = 404492871532531512702687929 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem previous28 : bound 28 (PaidMotif.priceP 17 92 27) (PaidMotif.priceT 17 92 27) = 316181706933648497906361790036 := by
  norm_num [bound,lam,intercept,PaidMotif.priceP,PaidMotif.priceT,PaidMotif.C,PaidMotif.E,Nat.factorial]
  have h : ⌈(22126846944286567110162382843580218/54702687:ℚ)⌉₊ = 404492871516285244089790011 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum28 (w : Almanac.Word 28) (hw : Almanac.IsSuperpermutation 28 w) :
    316181706933664744174974687954 ≤ w.length := at28 ▸ word_lower 9 (by decide) w hw

end Flank
#print axioms Flank.minimum19
