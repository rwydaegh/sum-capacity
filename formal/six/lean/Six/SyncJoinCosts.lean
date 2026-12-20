import Six.SyncJoinApprox
import Six.SyncJoinTags

/-! Continuity of the hot conditional divergence and the smoothed
marginal divergence, with the noise variances held fixed. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real Filter
open scoped ENNReal Topology

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n m : ℕ} {X : Ω → Space n} {Y : Ω → Space m}
    {U : ℕ → Ω → Space n} {V : ℕ → Ω → Space m}
    {p h : ℝ}

def hot (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m) (p h : ℝ) :=
  let J := readings μ X Y (normal n h) (normal m h)
  2 * (klDiv J ((normal n (p+h)).prod J.snd)).toReal

def marginal (μ : Measure Ω) (X : Ω → Space n) (p h : ℝ) :=
  2 * (klDiv ((μ.prod (normal n h)).map (side X)) (normal n (p+h))).toReal

theorem hot_eq (hx : Measurable X) (hy : Measurable Y) (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (hh : 0 < h) (hp : 0 < p+h) :
    hot μ X Y p h = H μ (units (fun _ => h) Y) -
      exitValue μ X Y (fun _ => p) (fun _ => h) h := by
  have he := (physical (P := fun _ => p) hx hy hi hj (fun _ => hh) (fun _ => hh) (fun _ => hp)).2
  simp only [FineBlock.gaussian_const] at he
  unfold hot exitValue
  linarith only [he]

theorem marginal_eq (hx : Measurable X) (hi : MemLp X 2 μ)
    (hh : 0 < h) (hp : 0 < p+h) :
    marginal μ X p h =
      (∑ i, reference p h (moment μ X i)) - H μ (units (fun _ => h) X) := by
  let S := fun _ : Fin n => h
  let B := fun _ : Fin n => p+h
  have hs : ∀ i, 0 < S i := fun _ => hh
  have hb : ∀ i, 0 < B i := fun _ => hp
  have hu := units_meas S hx
  have hp₁ : IsProbabilityMeasure (law μ (units S X)) := law_prob hu
  have he : (law μ (units S X)).map (roots hs) = (μ.prod (normal n h)).map (side X) := by
    have hm : MeasurePreserving (roots hs) (stdGaussian (Space n)) (normal n h) := by
      rw [← FineBlock.gaussian_const (axes n)]
      exact ⟨(roots hs).measurable,rfl⟩
    have ht := (MeasurePreserving.id μ).prod hm
    rw [law, Measure.map_map (roots hs).measurable
      (show Measurable (fun z : Ω × Space n => units S X z.1 + z.2)
        from (hu.comp measurable_fst).add measurable_snd),
      ← ht.map_eq, Measure.map_map (side_meas hx) ht.measurable]
    congr 1
    funext z
    change HeatBlocks.rootMap (axes n) S (HeatBlocks.inverseRoot (axes n) S (X z.1) + z.2) =
      X z.1 + HeatBlocks.rootMap (axes n) S z.2
    rw [map_add, HeatBlocks.rootMap_inv _ _ hs]
  have hr : (HeatBlocks.gaussian (axes n) (fun i => B i / S i)).map (roots hs) =
      normal n (p+h) := (root_ref hs hb).trans (FineBlock.gaussian_const (axes n) _)
  have hk := (diagonal_kl hu (units_lp S hi) (fun i => div_pos (hb i) (hs i))).2
  rw [kl_rearrange _ _ (roots hs), he, hr] at hk
  refine hk.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment_units X i (hs i)]
  exact reference_eq _ hh hp

omit [IsProbabilityMeasure μ] in
theorem Approx.lp (a : Approx μ X U) (l : ℕ) : MemLp (U l) 2 μ := by
  obtain ⟨B,hB,h⟩ := a.bound
  apply (memLp_two_iff_integrable_sq_norm (a.finite_meas l).aestronglyMeasurable).mpr
  exact hB.mono' (((a.finite_meas l).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h l ω)

theorem hot_limit (a : Approx μ X U) (b : Approx μ Y V)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ) (hh : 0 < h) (hp : 0 < p+h) :
    Tendsto (fun l => hot μ (U l) (V l) p h) atTop (𝓝 (hot μ X Y p h)) := by
  rw [hot_eq a.meas b.meas hi hj hh hp]
  simp_rw [fun l => hot_eq (a.finite_meas l) (b.finite_meas l) (a.lp l) (b.lp l) hh hp]
  exact ((b.scaled _).entropy).sub (a.exit b _ _ _)

theorem marginal_limit (a : Approx μ X U) (hi : MemLp X 2 μ) (hh : 0 < h) (hp : 0 < p+h) :
    Tendsto (fun l => marginal μ (U l) p h) atTop (𝓝 (marginal μ X p h)) := by
  rw [marginal_eq a.meas hi hh hp]
  simp_rw [fun l => marginal_eq (a.finite_meas l) (a.lp l) hh hp]
  exact (a.cost _ _).sub (a.scaled _).entropy

end Six.SyncJoin
