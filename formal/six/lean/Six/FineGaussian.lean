import Six.Basic
import Letters.LinearChaos

/-! Conditional on a fixed letter, the two Gaussian noises have
correlation a. Only the component centered within the letter pays
the contraction factor a². -/

noncomputable section

namespace Six.FineGaussian

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Real Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → E}

theorem pair_int (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

variable [IsProbabilityMeasure μ] [CompleteSpace E]

private theorem centered_inner (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {u v : E} (hu : (∫ x, f x ∂μ) = u) (hv : (∫ x, g x ∂μ) = v) :
    (∫ x, ⟪f x - u, g x - v⟫ ∂μ) = (∫ x, ⟪f x, g x⟫ ∂μ) - ⟪u, v⟫ := by
  have he (x : Ω) : ⟪f x - u, g x - v⟫ =
      (⟪f x, g x⟫ - ⟪v, f x⟫) - (⟪u, g x⟫ - ⟪u, v⟫) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v (f x)]
  have hi := pair_int hf hg
  have hj := pair_int (memLp_const v) hf
  have hk := pair_int (memLp_const u) hg
  have hl := integrable_const (μ := μ) ⟪u, v⟫
  simp_rw [he]
  rw [integral_sub (show Integrable (fun x => ⟪f x, g x⟫ - ⟪v, f x⟫) μ from hi.sub hj)
    (show Integrable (fun x => ⟪u, g x⟫ - ⟪u, v⟫) μ from hk.sub hl),
    integral_sub hi hj, integral_sub hk hl, integral_inner (hf.integrable (by simp)),
    integral_inner (hg.integrable (by simp)), hu, hv, integral_const, probReal_univ, one_smul,
    real_inner_comm v u, sub_self, sub_zero]

private theorem centered_energy (hf : MemLp f 2 μ) (u : E) (hu : (∫ x, f x ∂μ) = u) :
    (∫ x, ‖f x - u‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using centered_inner hf hf hu hu

end Moments

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → E} {a c : ℝ}

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

def turn (a : ℝ) (p : E × E) := a • p.1 + √(1 - a ^ 2) • p.2

theorem turn_law (ha : 0 < a) (ha' : a < 1) :
    MeasurePreserving (turn a) γ₂ γ :=
  Chaos.mix_stdGaussian ha ha'

private theorem centered_bound (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (h0 : (∫ x, g x ∂γ) = 0) (ha : 0 < a) (ha' : a < 1) (hc : 0 ≤ c) :
    2 * c * (∫ p, ⟪f p.1, g (turn a p)⟫ ∂γ₂) ≤
      c ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂γ) + a ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂γ) := by
  have h := LinearChaos.vector_contraction hf hg h0 ha ha'
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity : 0 ≤ 2 * c)).trans ?_
  have hF : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  have hh := sq_nonneg (c * √(∫ x, ‖f x‖ ^ 2 ∂γ) - a * √(∫ x, ‖g x‖ ^ 2 ∂γ))
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt hF, sq_sqrt hG] at hh
  linarith only [hh]

theorem conditional_bound (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (ha : 0 < a) (ha' : a < 1) (hc : 0 ≤ c) :
    2 * c * (∫ p, ⟪f p.1, g (turn a p)⟫ ∂γ₂) ≤
      c ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂γ) + a ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂γ) +
      (1 - a ^ 2) * ‖∫ x, g x ∂γ‖ ^ 2 := by
  let u := ∫ x, f x ∂γ
  let v := ∫ x, g x ∂γ
  have hf' : MemLp (fun x => f x - u) 2 γ := hf.sub (memLp_const _)
  have hg' : MemLp (fun x => g x - v) 2 γ := hg.sub (memLp_const _)
  have hz : (∫ x, g x - v ∂γ) = 0 := by
    rw [integral_sub (hg.integrable (by simp)) (integrable_const _),
      integral_const, probReal_univ, one_smul, show (∫ x, g x ∂γ) = v from rfl, sub_self]
  have h := centered_bound hf' hg' hz ha ha' hc
  have hp := turn_law (E := E) ha ha'
  have hg₂ : MemLp (fun p => g (turn a p)) 2 γ₂ := hg.comp_measurePreserving hp
  have hu : (∫ p : E × E, f p.1 ∂γ₂) = u :=
    measurePreserving_fst.hasLaw.integral_comp hf.aestronglyMeasurable
  have hv : (∫ p : E × E, g (turn a p) ∂γ₂) = v :=
    hp.hasLaw.integral_comp hg.aestronglyMeasurable
  rw [centered_inner (hf.comp_fst γ) hg₂ hu hv,
    centered_energy hf u rfl, centered_energy hg v rfl] at h
  have he := sq_nonneg ‖c • u - v‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at he
  change _ ≤ _ + (1 - a ^ 2) * ‖v‖ ^ 2
  linarith only [he, h]

/-- If the later test is the projection of the earlier one and its
conditional mean uses at most a fraction ρ of its second moment, the
squared contraction factor is ρ + (1 - ρ) a². -/
theorem projection {ι : Type*} [Fintype ι] (q : Law ι) (f g : ι → E → E)
    (hf : ∀ i, MemLp (f i) 2 γ) (hg : ∀ i, MemLp (g i) 2 γ)
    (ha : 0 < a) (ha' : a < 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hm : (∑ i, q.prob i * ‖∫ x, g i x ∂γ‖ ^ 2) ≤
      ρ * ∑ i, q.prob i * ∫ x, ‖g i x‖ ^ 2 ∂γ)
    (hp : (∑ i, q.prob i * ∫ p, ⟪f i p.1, g i (turn a p)⟫ ∂γ₂) =
      ∑ i, q.prob i * ∫ x, ‖g i x‖ ^ 2 ∂γ) :
    (∑ i, q.prob i * ∫ x, ‖g i x‖ ^ 2 ∂γ) ≤
      (ρ + (1 - ρ) * a ^ 2) * ∑ i, q.prob i * ∫ x, ‖f i x‖ ^ 2 ∂γ := by
  let c := a ^ 2 + (1 - a ^ 2) * ρ
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  have he : ρ + (1 - ρ) * a ^ 2 = c := by unfold c; ring
  have hh : 2 * c * (∑ i, q.prob i * ∫ p, ⟪f i p.1, g i (turn a p)⟫ ∂γ₂) ≤
      c ^ 2 * (∑ i, q.prob i * ∫ x, ‖f i x‖ ^ 2 ∂γ) +
      a ^ 2 * (∑ i, q.prob i * ∫ x, ‖g i x‖ ^ 2 ∂γ) +
      (1 - a ^ 2) * (∑ i, q.prob i * ‖∫ x, g i x ∂γ‖ ^ 2) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine le_trans (le_of_eq (mul_left_comm _ _ _)) ?_
    refine (mul_le_mul_of_nonneg_left (conditional_bound (hf i) (hg i) ha ha' hc.le)
      (q.nonneg i)).trans_eq ?_
    ring
  rw [hp] at hh
  rw [he]
  apply le_of_mul_le_mul_left _ hc
  have he' := mul_le_mul_of_nonneg_left hm ha2
  have hb := hh.trans (add_le_add le_rfl he')
  rw [add_assoc, show ∀ x : ℝ, a ^ 2 * x + (1 - a ^ 2) * (ρ * x) = c * x by
    intro x; unfold c; ring] at hb
  linarith only [hb]

end Six.FineGaussian
