import Six.MeanCovResidualKernel

/-! The covariance bound on each positive posterior class is uniform
over the observed pilot. Averaging the class bounds gives a bound in
every direction on the original experiment. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  FrameBridge FrameLabel PilotCharge Comparison AngleBridge
open scoped RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "C" => Design.code F ∘ AngleTerminal.Experiment.msg e
local notation "K" => PilotSeed.postKernel T.s T.hp
local notation "W" => PilotSeed.weightKernel T.s T.hw

def directResidual (ω : (e).Ω) := (F).part (x.X ((e).msg ω)) - T.directMean ω

theorem symbol_lp : MemLp ((F).symbol ∘ (C)) 2 (e).law := by
  have hc := (measurable_of_finite (F).code).comp (e).msg_meas
  rw [memLp_two_iff_integrable_sq_norm
    ((measurable_of_finite (F).symbol).comp hc).aestronglyMeasurable]
  exact (Integrable.of_finite (f := fun i => ‖(F).symbol i‖^2)).comp_measurable hc

theorem residual_lp : MemLp T.directResidual 2 (e).law := by
  have h := T.symbol_lp.sub (T.symbol_lp.condExp (m := (e).labels) (by norm_num))
  have he : T.directResidual = ((F).symbol ∘ (C)) - T.directMean := by
    funext ω
    simp only [directResidual, Pi.sub_apply,Function.comp_apply,Design.signal]
  rw [he]
  exact h

theorem posterior_bound (hδ : t.δ ≤ 1) (u : Space (F).dimV) (y : Space (F).dimK) :
    (∫ a, ∫ i, ⟪u,(F).symbol i - ∫ b, (F).symbol b ∂K (y,a)⟫^2 ∂K (y,a) ∂W y) ≤ ‖u‖^2 := by
  change (∫ a, ∫ i, ⟪u,(F).symbol i - ∫ b, (F).symbol b ∂((T.s y).post a).dist⟫^2
    ∂((T.s y).post a).dist ∂(T.s y).weight.dist) ≤ _
  rw [Law.integral_dist]
  calc
    _ ≤ ∑ a, (T.s y).weight.prob a * ‖u‖^2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [smul_eq_mul]
      rcases ((T.s y).weight.nonneg a).eq_or_lt with ha | ha
      · rw [← ha,zero_mul,zero_mul]
      have hb := Label.NoGain.covariance_scaled (x := (F).symbol)
        (c := 1+t.δ) (p := (T.s y).post a)
        (Label.Split.Optimal.noGain (T.optimal y) ha)
        (by linarith only [t.δ_pos]) t.r_pos u
      rw [Law.integral_dist,Law.integral_dist]
      simp only [smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) ha.le
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by linarith only [t.r_small, mul_le_mul_of_nonneg_right hδ t.r_pos.le])
    _ = _ := by rw [← Finset.sum_mul, (T.s y).weight.total, one_mul]

theorem direct_direction (hδ : t.δ ≤ 1) (u : Space (F).dimV) :
    (∫ ω, ⟪u,T.directResidual ω⟫^2 ∂(e).law) ≤ ‖u‖^2 := by
  obtain ⟨L,hl,he,hj⟩ := T.coupled
  have hc := (measurable_of_finite (F).code).comp (e).msg_meas
  have hi : Integrable (fun ω => ⟪u,T.directResidual ω⟫^2) (e).law :=
    (T.residual_lp.continuousLinearMap_comp (innerSL ℝ u)).integrable_sq
  have hr (ω : (e).Ω) : T.directResidual ω = (F).symbol ((C) ω) -
      (e).law[(F).symbol ∘ (C) | MeasurableSpace.comap L inferInstance] ω := by
    simp only [directResidual,directMean,he,Function.comp_apply,Design.signal]
  simp_rw [hr] at hi ⊢
  rw [MeanCov.posterior_integral hl hc hj (F).symbol (fun z => ⟪u,z⟫^2)
    (by fun_prop) (fun _ => sq_nonneg _) hi]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integrable_const (‖u‖^2)) (ae_of_all _ (T.posterior_bound hδ u))).trans_eq ?_
  simp

end Six.FrameClean.Table
