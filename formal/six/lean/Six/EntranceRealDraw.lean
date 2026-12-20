import Six.EntranceRealConditional
import Six.EntranceRealTransport

/-! First sample the observed labels, then the symbol from its
posterior and the independent Gaussian. Both the conditional score
and the actual residual have finite second moments on this space. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory HeatBlocks FineDiagonal Letters Letters.Entropy Letters.Channel
  Comparison Comparison.TwoRows Finset Real InformationDerivative
open scoped RealInnerProductSpace ProbabilityTheory

section

variable {ι E Ω : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem weighted_lp {p : Ω → ι → ℝ} {V : Ω → ι → E}
    (hp : ∀ i, Measurable (fun w => p w i))
    (h₀ : ∀ w i, 0 ≤ p w i) (h₁ : ∀ w, ∑ i, p w i = 1)
    (hi : ∀ i, MemLp (fun w => V w i) 2 μ) :
    MemLp (fun w => ∑ i, p w i • V w i) 2 μ := by
  refine memLp_finsetSum univ fun i _ => (hi i).mono
    ((hp i).aestronglyMeasurable.smul (hi i).aestronglyMeasurable) ?_
  refine ae_of_all _ fun w => ?_
  rw [norm_smul,Real.norm_of_nonneg (h₀ w i)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((single_le_sum (f := p w)
    (fun j _ => h₀ w j) (mem_univ i)).trans_eq (h₁ w))

theorem conditional_score_lp [FiniteDimensional ℝ E] {p : Ω → Law ι} {V : Ω → ι → E} {Y : Ω → E}
    (hp : Measurable (fun w => (p w).prob))
    (hV : ∀ i, Measurable (fun w => V w i))
    (hY : Measurable Y) (hi : ∀ i, MemLp (fun w => V w i) 2 μ) (hj : MemLp Y 2 μ) :
    MemLp (fun w => ShiftLaw.score (p w) (V w) (Y w)) 2 μ := by
  have ha (i : ι) : Measurable (fun w => atom (p w) (V w) i (Y w)) := by
    unfold atom Score.component weight
    exact (((measurable_pi_apply i).comp hp).div_const _).mul
      ((measurable_const.mul (((hY.sub (hV i)).norm).pow_const 2)).exp)
  have he (i : ι) : Measurable (fun w => post (p w) (V w) (Y w) i) :=
    (ha i).div (Finset.measurable_fun_sum univ fun j _ => ha j)
  simp_rw [InformationDerivative.score_eq]
  exact hj.sub (weighted_lp he (fun w => post_nonneg _ _ _) (fun w => post_sum _ _ _) hi)

end

namespace Classes

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (k : Constants) (v : Reference) (b : Heats) (u : ℝ)

local notation "γ" => stdGaussian (Space n)
local notation "D" => (Ω × ι) × Space n

def draw := (a.μ ⊗ₘ a.posterior).prod γ

instance draw_prob : IsProbabilityMeasure a.draw := by
  let := a.prob
  unfold draw
  infer_instance

theorem draw_eq {f : D → ℝ} (hi : Integrable f a.draw) :
    (∫ z, f z ∂a.draw) =
      ∫ w, ∑ i, (a.p w).prob i * ∫ z, f ((w,i),z) ∂γ ∂a.μ := by
  let := a.prob
  unfold draw at hi ⊢
  rw [integral_prod _ hi,Measure.integral_compProd hi.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change (∫ i, (∫ z, f ((w,i),z) ∂γ) ∂(a.p w).dist) = _
  rw [Law.integral_dist]
  rfl

omit [MeasurableSingletonClass ι] in
private theorem mean_lp :
    MemLp (fun z : D => ∑ i, (a.q z.1.1).prob i • a.x i) 2 a.draw := by
  exact weighted_lp (p := fun z : D => (a.q z.1.1).prob) (V := fun _ => a.x)
    (fun i => (measurable_pi_apply i).comp (a.hq.comp measurable_fst.fst))
    (fun z => (a.q z.1.1).nonneg) (fun z => (a.q z.1.1).total) (fun _ => memLp_const _)

theorem X_lp : MemLp (fun z : D => a.X z.1.1 z.1.2) 2 a.draw :=
  (MemLp.of_bound ((measurable_of_finite a.x).comp measurable_fst.snd).aestronglyMeasurable
    ‖a.x‖ (ae_of_all _ fun z => norm_le_pi_norm a.x z.1.2)).sub a.mean_lp

omit [MeasurableSingletonClass ι] in
theorem noise_draw_lp : MemLp (fun z : D => z.2) 2 a.draw := by
  let := a.prob
  exact (IsGaussian.memLp_two_id (μ := γ)).comp_snd _

def residual (z : D) := a.Z k v b u z.1.1 z.1.2 z.2

def coordinate (j : κ) (z : D) := a.F k v b u z.1.1 j z.1.2 z.2

theorem residual_lp : MemLp (a.residual k v b u) 2 a.draw :=
  a.X_lp.add (a.noise_draw_lp.continuousLinearMap_comp (rootMap a.e (a.S k v b u)))

theorem coordinate_lp (j : κ) : MemLp (a.coordinate k v b u j) 2 a.draw := by
  let T := a.S k v b u
  let L := inverseRoot a.e T
  let V (z : D) := centers a.e (a.X z.1.1) T
  let Y (z : D) := V z z.1.2 + z.2
  have hm : Measurable (fun z : D => ∑ i, (a.q z.1.1).prob i • a.x i) :=
    Finset.measurable_fun_sum univ fun i _ =>
      ((measurable_pi_apply i).comp (a.hq.comp measurable_fst.fst)).smul measurable_const
  have hv (i : ι) : Measurable (fun z => V z i) :=
    L.continuous.measurable.comp (measurable_const.sub hm)
  have hy : Measurable Y := (L.continuous.measurable.comp
    (((measurable_of_finite a.x).comp measurable_fst.snd).sub hm)).add measurable_snd
  have hi (i : ι) : MemLp (fun z => V z i) 2 a.draw :=
    ((memLp_const (a.x i)).sub a.mean_lp).continuousLinearMap_comp L
  have hj : MemLp Y 2 a.draw := (a.X_lp.continuousLinearMap_comp L).add a.noise_draw_lp
  have hh := conditional_score_lp (p := fun z : D => a.p z.1.1) (V := V)
    (a.hp.comp measurable_fst.fst) hv hy hi hj
  exact (hh.continuousLinearMap_comp (innerSL ℝ (a.e j))).const_mul (√(T j))⁻¹

end Classes
end Six.EntranceReal
