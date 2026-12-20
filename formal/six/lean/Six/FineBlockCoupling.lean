import Six.PathCoupling
import Six.HeatBlocksLaw
import Six.HeatBlocksContraction

/-! The diagonal Gaussian reference for a noisy word. The largest
reference variance converts the cost in whitened coordinates back to
the squared distance between the original observations. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
open HeatBlocks Real
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {κ : Type} [Fintype κ]

structure Coupling (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n)
    (Q : κ → ℝ) (t q : ℝ) where
  μ : Measure (PathFlow.Pair n)
  prob : IsProbabilityMeasure μ
  first : MeasurePreserving Prod.fst μ (x.law t)
  second : MeasurePreserving Prod.snd μ (HeatBlocks.gaussian e (fun k => Q k + t))
  cost : (∫ z, ‖z.1 - z.2‖^2 ∂μ) ≤ (q+t) * HeatBlocks.D e x.p x.X Q (fun _ => t)
  integrable : Integrable (fun z => ‖z.1-z.2‖^2) μ

attribute [instance] Coupling.prob

variable (e : OrthonormalBasis κ ℝ (Space n)) (B : κ → ℝ) {b : ℝ}

/-- The diagonal square root has squared operator norm at most any
common upper bound on the variances. -/
theorem root_sq_le (hB : ∀ i, 0 < B i) (hub : ∀ i, B i ≤ b) (y : Space n) :
    ‖rootMap e B y‖^2 ≤ b * ‖y‖^2 := by
  rw [← e.sum_sq_inner_right, ← e.sum_sq_inner_right y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [rootMap, FineRotation.diag_inner, mul_pow, sq_sqrt (hB i).le]
  exact mul_le_mul_of_nonneg_right (hub i) (sq_nonneg _)

/-- The input law may be arbitrary and the weighted cost can be infinite. -/
theorem diagonal_transport (hB : ∀ i, 0 < B i) (hub : ∀ i, B i ≤ b) (hb : 0 ≤ b)
    (ν : Measure (Space n)) [IsProbabilityMeasure ν] :
    ∃ η : Measure (PathFlow.Pair n), IsProbabilityMeasure η ∧
      MeasurePreserving Prod.fst η ν ∧ MeasurePreserving Prod.snd η (gaussian e B) ∧
      (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖^2) ∂η) ≤
        ENNReal.ofReal b * (2 * klDiv ν (gaussian e B)) := by
  let L : Space n ≃L[ℝ] Space n := ContinuousLinearEquiv.equivOfInverse
    (rootMap e B) (inverseRoot e B) (inv_rootMap e B hB) (rootMap_inv e B hB)
  obtain ⟨K,hK,h₁,h₂,hcost⟩ := VectorTransport.covariance L (Kernel.const Unit ν)
  refine ⟨K (),inferInstance,⟨measurable_fst,h₁ ()⟩,⟨measurable_snd,h₂ ()⟩,?_⟩
  have he (y : Space n) :
      ENNReal.ofReal (‖y‖^2) ≤ ENNReal.ofReal b * ENNReal.ofReal (‖L.symm y‖^2) := by
    rw [← ENNReal.ofReal_mul hb]
    have h : ‖L (L.symm y)‖^2 ≤ b * ‖L.symm y‖^2 := root_sq_le e B hB hub _
    rw [L.apply_symm_apply] at h
    exact ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal b * ENNReal.ofReal (‖L.symm (z.1-z.2)‖^2) ∂K () :=
      lintegral_mono fun z => he (z.1-z.2)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hcost ()) _

theorem law_const (x : Word n) (t : ℝ) :
    HeatBlocks.law e x.p x.X (fun _ => t) = x.law t := by
  have hn := Noisy.law_index x t
  have hs : MeasurePreserving (fun w : Space n => √t • w) (stdGaussian (Space n))
      (GaussianInputs.normal n t) := ⟨by fun_prop,rfl⟩
  have hp := (MeasurePreserving.id x.p.dist).prod hs
  rw [← hn.map_eq, ← hp.map_eq, Measure.map_map hn.measurable hp.measurable, HeatBlocks.law]
  congr 1
  funext w
  exact congrArg (x.X w.1 + ·) (FineRotation.diag_const e (√t) w.2)

/-- A noisy finite word and its diagonal Gaussian reference. -/
theorem coupling (x : Word n) (Q : κ → ℝ) {t q : ℝ}
    (ht : 0 < t) (hq : 0 ≤ q) (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ q) :
    Nonempty (Coupling e x Q t q) := by
  have hB (i : κ) : 0 < Q i + t := add_pos_of_nonneg_of_pos (hQ i) ht
  have hb : 0 ≤ q+t := by positivity
  obtain ⟨η,hη,h₁,h₂,hcost⟩ := diagonal_transport e (fun i => Q i+t) hB
    (fun i => add_le_add_left (hQ' i) t) hb (x.law t)
  have he := HeatBlocks.D_kl e x.p x.X Q (fun _ => t) (fun _ => ht) hB
  rw [law_const] at he
  have hnn := HeatBlocks.D_nonneg e x.p x.X Q (fun _ => t) (fun _ => ht) hB
  have htwo (d : ℝ) : 2 * ENNReal.ofReal (d/2) = ENNReal.ofReal d := by
    calc
      _ = ENNReal.ofReal (2*(d/2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = _ := by ring_nf
  rw [he, htwo, ← ENNReal.ofReal_mul hb] at hcost
  have hm : Measurable (fun z : PathFlow.Pair n => ‖z.1-z.2‖^2) := by fun_prop
  have hn : ∀ᵐ z ∂η, 0 ≤ ‖z.1-z.2‖^2 := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun z => ‖z.1-z.2‖^2) η :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hcost ENNReal.ofReal_lt_top)⟩
  refine ⟨η,hη,h₁,h₂,?_,hi⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb hnn), ofReal_integral_eq_lintegral_ofReal hi hn]
  exact hcost

end Six.FineBlock
