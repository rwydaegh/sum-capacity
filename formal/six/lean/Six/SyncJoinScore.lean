import Six.SyncJoinLimits
import Six.SyncFast

/-! Discarding the other coordinates reduces Fisher information.
Test the score in the full experiment against the marginal score
lifted to the same Gaussian noise space. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw HeatBlocks Real Finset
open scoped RealInnerProductSpace

variable {n m : ℕ}

theorem snd_stack (x : Space n) (y : Space m) : sndMap n m (stack x y) = y :=
  congrArg Prod.snd ((unstack n m).apply_symm_apply (x,y))

theorem snd_std (n m : ℕ) :
    MeasurePreserving (sndMap n m) (stdGaussian (Space (n+m))) (stdGaussian (Space m)) := by
  refine ⟨(sndMap n m).continuous.measurable, ?_⟩
  have he : sndMap n m ∘ pack n m = Prod.snd := funext fun p => snd_stack _ _
  rw [← pack_std, Measure.map_map (sndMap n m).continuous.measurable (pack n m).measurable,
    he, ← Measure.snd, Measure.snd_prod]

theorem inner_snd (z : Space (n+m)) (j : Fin m) :
    ⟪axes (n+m) (Fin.natAdd n j),z⟫ = ⟪axes m j, sndMap n m z⟫ := by
  simp only [axes, EuclideanSpace.basisFun_inner]
  rfl

private theorem score_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    2 * (∫ z, f z * g z ∂μ) ≤ (∫ z, (f z)^2 ∂μ) + ∫ z, (g z)^2 ∂μ := by
  rw [← integral_const_mul, ← integral_add hf.integrable_sq hg.integrable_sq]
  exact integral_mono ((hf.integrable_mul hg).const_mul _) (hf.integrable_sq.add hg.integrable_sq)
    (fun z => by dsimp; nlinarith only [sq_nonneg (f z-g z)])

variable {ι : Type} [Fintype ι] (p : Law ι) (x : ι → Space (n+m)) (j : Fin m)

local notation "E" => Space (n+m)
local notation "G" => stdGaussian (Space (n+m))
local notation "R" => stdGaussian (Space m)
local notation "L" => sndMap n m
local notation "i₀" => Fin.natAdd n j

theorem score_projection :
    (∑ a, p.prob a * ∫ z, (axis (axes m) p (L ∘ x) j a z)^2 ∂R) ≤
      ∑ a, p.prob a * ∫ z, (axis (axes (n+m)) p x i₀ a z)^2 ∂G := by
  let v := L ∘ x
  let f := axis (axes (n+m)) p x i₀
  let g := axis (axes m) p v j
  let lift : Space m →L[ℝ] E :=
    (unstack n m).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Space n) (Space m))
  let t (y : E) := lift (score p v (L y))
  have hg (a) : MemLp (g a ∘ L) 2 G :=
    (axis_lp (axes m) p v j a).comp_measurePreserving (snd_std n m)
  have ht (a) : MemLp (fun z => t (x a+z)) 2 G := by
    simp only [t, map_add]
    exact ((Heat.S_lp p v a).comp_measurePreserving (snd_std n m)).continuousLinearMap_comp lift
  have he (a) (z : E) : ⟪axes (n+m) i₀,t (x a+z)⟫ = g a (L z) := by
    rw [inner_snd]
    unfold t
    rw [map_add (sndMap n m)]
    change ⟪axes m j,L (stack (0 : Space n) (score p v (L (x a)+L z)))⟫ = _
    rw [snd_stack]
    rfl
  have hp := test_axis (axes (n+m)) p x i₀ t ht
  simp_rw [he] at hp
  have hn (a) :
      (∫ z, ⟪axes (n+m) i₀,z⟫ * g a (L z) ∂G) =
        ∫ z, g a z * ⟪axes m j,z⟫ ∂R := by
    simp_rw [inner_snd, mul_comm _ (g a _)]
    exact (snd_std n m).hasLaw.integral_comp
      ((axis_lp (axes m) p v j a).integrable_mul (noise_lp (axes m) j)).aestronglyMeasurable
  simp_rw [hn] at hp
  have hc : (∑ a, p.prob a * ∫ z, f a z * g a (L z) ∂G) =
      ∑ a, p.prob a * ∫ z, (g a z)^2 ∂R := hp.trans (noise_axis (axes m) p v j)
  have hu (a) : (∫ z, (g a (L z))^2 ∂G) = ∫ z, (g a z)^2 ∂R :=
    (snd_std n m).hasLaw.integral_comp (axis_lp (axes m) p v j a).integrable_sq.aestronglyMeasurable
  have hh (a) : 2 * (∫ z, f a z * g a (L z) ∂G) ≤
      (∫ z, (f a z)^2 ∂G) + (∫ z, (g a z)^2 ∂R) := by
    rw [← hu]
    exact score_bound (axis_lp (axes (n+m)) p x i₀ a) (hg a)
  have hs := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (hh a) (p.nonneg a)
  simp only [mul_add, sum_add_distrib, mul_left_comm (p.prob _) (2:ℝ), ← mul_sum, hc] at hs
  change (∑ a, p.prob a * ∫ z, (g a z)^2 ∂R) ≤ ∑ a, p.prob a * ∫ z, (f a z)^2 ∂G
  linarith only [hs]

end Six.SyncJoin
