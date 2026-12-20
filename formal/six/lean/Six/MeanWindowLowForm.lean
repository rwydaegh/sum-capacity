import Six.SyncJoinWindows

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open SyncJoin

theorem form_eq {n p : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Space n} (hz : MemLp Z 2 μ) (f : Fin p → Fin n) (u : Fin p → ℝ) :
    form (matrix μ Z f) u = ∫ ω, (∑ i, u i * Z ω (f i))^2 ∂μ := by
  have h (i : Fin p) : MemLp (fun ω => Z ω (f i)) 2 μ :=
    hz.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (f i))
  have hh (i j : Fin p) : Integrable (fun ω =>
      u i * u j * (Z ω (f i) * Z ω (f j))) μ :=
    ((h i).integrable_mul (h j)).const_mul _
  calc
    _ = ∫ ω, ∑ i, ∑ j, u i * u j * (Z ω (f i) * Z ω (f j)) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hh i j)]
      simp only [matrix, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [sq, sum_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Six.MeanWindowLow
