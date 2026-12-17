import TwoSidedFinish
import MixedFinish

namespace MixedStrips.TwoSided
open _root_.ChainReturns
open SuperpermutationBounds.ChainReturns

theorem benchmarks :
    MixedStrips.mixedBound 4 = 93891141151 ∧ mixedBound 4 = 93891141154 ∧
    MixedStrips.mixedBound 5 = 377929702570518 ∧ mixedBound 5 = 377929702570911 ∧
    MixedStrips.mixedBound 6 = 2560989430178893114 ∧ mixedBound 6 = 2560989430180292444 := by
  norm_num [MixedStrips.mixedBound,mixedBound,returnOne,Nat.lcm,
    MixedStrips.priceP,MixedStrips.priceT,MixedStrips.denominator,priceP,priceT,denominator,
    SuperpermutationLowerBound.ChainReturns.bound,SuperpermutationLowerBound.ChainReturns.lam,
    SuperpermutationLowerBound.ChainReturns.intercept,onePeriod,oneMean,Nat.factorial,← Int.ceil_toNat]

end MixedStrips.TwoSided
#print axioms MixedStrips.TwoSided.benchmarks
