import Six.FarFinal
import Six.EndRates
import Six.Noisy

/-! Explicit ranges of sum capacity. These bounds use no
assumption about the comparison near time division. -/
noncomputable section
namespace Six
open Letters.Operational

variable {a b g P : ℝ}

/-- The last two formulas match capacity throughout the range where
the coarse label pays for replacing the interference by Gaussian noise. -/
theorem far_capacity (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g ≤ 1/8192)
    (hP : 0 ≤ P) (hM : 4097 ≤ g^2*P) :
    sumCapacity a b P P = if P ≤ star g then fifth g P else sixth g P := by
  apply le_antisymm (Euler.far_upper hg hg' hP hM ha hb)
  have h₁ : g < 1 := by linarith
  split
  · have h := EndRates.achieve_fifth ha hb hg h₁ (by linarith : 1 - g ≤ g^2*P)
    simpa only [add_halves] using le_sumCapacity a b h
  · rename_i h
    simpa only [add_halves] using le_sumCapacity a b
      (EndRates.achieve_sixth ha hb hg h₁ (le_of_not_ge h))

/-- The last branch has an explicit threshold in both gain and power. -/
theorem last_capacity (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg' : g ≤ 1/8192)
    (hP : 0 ≤ P) (hstar : star g ≤ P) :
    sumCapacity a b P P = sixth g P := by
  apply le_antisymm (Euler.sixth_upper hg hg' hP hstar ha hb)
  simpa only [add_halves] using le_sumCapacity a b
    (EndRates.achieve_sixth ha hb hg (by linarith) hstar)

end Six
