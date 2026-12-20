import Six.MeanWindowLowForm
import Six.MeanDegradeJoined
import Six.DirectSimMean

/-! The high part of the second input is the original high reading
normalized by the square root of the reference variance. This identity
does not depend on the choice of Gaussian partners in the low block. -/

noncomputable section
namespace Six.MeanWindowHigh

open MeasureTheory ProbabilityTheory Letters.Channel SyncJoin MeanDegrade CostLow Real Finset
  DirectSim
open scoped RealInnerProductSpace

variable {a l p c h r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)
    (s : Setup p r)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Space c × Space r} {U : Ω → Space h} {v t E : ℝ}
    (J : Joined μ X U v t E)

theorem form_eq (hx : Measurable X) (hz : MemLp (second e A L g s X U) 2 J.law)
    (u : Space r) :
    form (highMatrix (n := p) (m := r) J.law (second e A L g s X U)) u =
      (∫ ω, ⟪u,(X ω).2⟫^2 ∂μ) / s.q := by
  let Z := second e A L g s X U
  have he (ω : CostLow.Sample Ω h c) :
      (∑ i, u i * Z ω (Fin.natAdd p i)) = (√s.q)⁻¹ * ⟪u,(X ω.1.1).2⟫ := by
    simp only [Z,second,MeanDegrade.encode,stack_right,PiLp.smul_apply,smul_eq_mul,
      warm,PiLp.inner_apply,Real.inner_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hi : (∫ ω, ⟪u,(X ω.1.1).2⟫^2 ∂J.law) = ∫ ω, ⟪u,(X ω).2⟫^2 ∂μ :=
    J.original.hasLaw.integral_comp (f := fun ω => ⟪u,(X ω).2⟫^2) (by fun_prop)
  change form (matrix J.law Z (Fin.natAdd p)) u.ofLp = _
  rw [MeanWindowLow.form_eq hz]
  change (∫ ω, (∑ i, u i * Z ω (Fin.natAdd p i))^2 ∂J.law) = _
  simp_rw [he,mul_pow,inv_pow,Real.sq_sqrt (s.hd.trans_le s.hdq).le]
  rw [integral_const_mul,hi,inv_mul_eq_div]

variable [IsProbabilityMeasure μ]

theorem second_window (hx : Measurable X) (hu : Measurable U) (hg : 0 ≤ g)
    (hi : Center μ X) (hj : Center μ U) (hq : 1 ≤ s.q ∧ s.q ≤ 3)
    (hc : ∀ u : Space r, 1/64*‖u‖^2 ≤ (∫ ω, ⟪u,(X ω).2⟫^2 ∂μ) ∧
      (∫ ω, ⟪u,(X ω).2⟫^2 ∂μ) ≤ 50*‖u‖^2) (u : Fin r → ℝ) :
    1/256 * (∑ i, u i^2) ≤ form (highMatrix (n := p) (m := r) J.law
      (second e A L g s X U)) u ∧
    form (highMatrix (n := p) (m := r) J.law (second e A L g s X U)) u ≤
      128 * (∑ i, u i^2) := by
  let z : Space r := WithLp.toLp 2 u
  have hz := (second_moments e A L g J s hx hu hg hi.1 hj.1 hi.2 hj.2).1
  have he : form (highMatrix (n := p) (m := r) J.law (second e A L g s X U)) u =
      (∫ ω, ⟪z,(X ω).2⟫^2 ∂μ) / s.q := form_eq e A L g s J hx hz z
  have hn : (∑ i, u i^2) = ‖z‖^2 := (EuclideanSpace.real_norm_sq_eq z).symm
  have hq' := s.hd.trans_le s.hdq
  rw [he,hn,le_div_iff₀ hq',div_le_iff₀ hq']
  constructor
  · linarith only [(hc z).1,mul_le_mul_of_nonneg_right hq.2 (sq_nonneg ‖z‖),sq_nonneg ‖z‖]
  · linarith only [(hc z).2,mul_le_mul_of_nonneg_right hq.1 (sq_nonneg ‖z‖),sq_nonneg ‖z‖]

end Six.MeanWindowHigh
