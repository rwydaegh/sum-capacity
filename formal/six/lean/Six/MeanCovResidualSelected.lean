import Six.MeanCovResidualRows

/-! Drop the label-measurable part of each row. The remaining rows
are distinct coordinates of a single error vector. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Finset
open scoped RealInnerProductSpace

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l m p r : ℕ} {S : MeasurableSpace Ω}
    {X : Ω → Space l} {Y : Ω → Space m} {R : Ω → Space r}
    (A : Space m →L[ℝ] Space p)

private def realCoord {n : ℕ} (i : Fin n) : Space n →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i

local notation "V" => (fun ω => Y ω - μ[Y | S] ω)
local notation "Z" => (fun ω => A (V ω))

set_option maxHeartbeats 600000 in
theorem selected_cross (hs : S ≤ mΩ)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hr : MemLp R 2 μ)
    (ha : ∀ z, ‖A z‖^2 ≤ ‖z‖^2)
    (hb : ∀ u, (∫ ω, ⟪u,V ω⟫^2 ∂μ) ≤ ‖u‖^2)
    (ι : Fin l ↪ Fin r)
    (hm : ∀ i, Measurable[S] (fun ω => X ω i - R ω (ι i))) :
    (∑ i, ∑ j, (∫ ω, X ω i * Z ω j ∂μ)^2) ≤ ∫ ω, ‖R ω‖^2 ∂μ := by
  have hz : MemLp Z 2 μ :=
    (hy.sub (hy.condExp (m := S) (by norm_num))).continuousLinearMap_comp A
  have hi (i : Fin r) : MemLp (fun ω => R ω i) 2 μ :=
    hr.continuousLinearMap_comp (realCoord i)
  have he (i : Fin l) (j : Fin p) :
      (∫ ω, X ω i * Z ω j ∂μ) = ∫ ω, R ω (ι i) * Z ω j ∂μ := by
    have hu : MemLp (fun ω => X ω i) 2 μ :=
      hx.continuousLinearMap_comp (realCoord i)
    have hv : MemLp (fun ω => Z ω j) 2 μ :=
      hz.continuousLinearMap_comp (realCoord j)
    have hu' : Integrable (fun ω => X ω i * Z ω j) μ := hu.integrable_mul hv
    have hi' : Integrable (fun ω => R ω (ι i) * Z ω j) μ := (hi _).integrable_mul hv
    rw [← sub_eq_zero,← integral_sub hu' hi']
    simp only [← sub_mul]
    exact orthogonal (mΩ := mΩ) (μ := μ) (S := S) hs hy (hu.sub (hi (ι i))) (hm i) ((realCoord j).comp A)
  simp_rw [he]
  refine (sum_le_sum (s := univ) (fun i _ =>
    row_bound (mΩ := mΩ) (μ := μ) hz (hi (ι i))
      (contract_direction (mΩ := mΩ) (μ := μ) (Y := V) A ha hb))).trans ?_
  have hi' (i : Fin r) : 0 ≤ ∫ ω, (R ω i)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map ι))
    (f := fun i => ∫ ω, (R ω i)^2 ∂μ) (fun i _ _ => hi' i)
  rw [sum_map] at hh
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => (hi i).integrable_sq)]
  exact hh

theorem known_cross (hs : S ≤ mΩ) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hm : Measurable[S] X) : (∑ i, ∑ j, (∫ ω, X ω i * Z ω j ∂μ)^2) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have hi : MemLp (fun ω => X ω i) 2 μ := hx.continuousLinearMap_comp (realCoord i)
  have he : (∫ ω, X ω i * Z ω j ∂μ) = 0 :=
    orthogonal (mΩ := mΩ) (μ := μ) (S := S) hs hy hi ((realCoord i).continuous.measurable.comp hm)
      ((realCoord j).comp A)
  rw [he,zero_pow (by decide : 2 ≠ 0)]

end Six.MeanCov
