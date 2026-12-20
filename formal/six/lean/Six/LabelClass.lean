import Six.LabelBounds
import Six.Dual
import Six.LabelIntegral
import Six.LabelKernel

/-! The maximizing finite label and its positive classes. The noisy
reading is expressed in units of its standard deviation. The residual
and covariance bounds use the original coordinates of the letter. -/

noncomputable section

namespace Six.Label
open Letters Entropy InformationDerivative Real MeasureTheory Finset
open scoped RealInnerProductSpace

variable {ι α : Type} [Fintype ι] [Fintype α]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x : ι → E} {r c : ℝ} {p : Law ι}

structure ClassBounds (x : ι → E) (r c : ℝ) (p : Law ι) : Prop where
  noGain : NoGain (fun i => (√r)⁻¹ • x i) c p
  sdpi : SDPI (fun i => (√r)⁻¹ • x i) ((c-1)/c) p
  correlation : ∀ f : ι → ℝ, (∑ i, p.prob i * f i) = 0 →
    (∫ y, pdf p (fun i => (√r)⁻¹ • x i) y *
      (∑ i, post p (fun j => (√r)⁻¹ • x j) y i * f i)^2) ≤
      (c-1)/c * ∑ i, p.prob i * f i ^ 2
  mgf : ∀ v : E, (∑ i, p.prob i * exp ⟪v, centered p x i⟫) ≤ exp ((c-1)*r*‖v‖^2 / 2)
  covariance : ∀ v : E, (∑ i, p.prob i * ⟪v, centered p x i⟫^2) ≤ (c-1)*r*‖v‖^2

theorem ClassBounds.energy (h : ClassBounds x r c p) :
    (∑ i, p.prob i * ‖centered p x i‖^2) ≤ (Module.finrank ℝ E : ℝ) * ((c-1)*r) := by
  let e := stdOrthonormalBasis ℝ E
  have hh := sum_le_sum (s := univ) (fun j _ => h.covariance (e j))
  rw [sum_comm] at hh
  rw [mul_left_comm (Module.finrank ℝ E : ℝ)]
  simpa only [← mul_sum, e.sum_sq_inner_right, e.orthonormal.1, one_pow, mul_one, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] using hh

theorem Split.Optimal.classBounds {s : Split p α} (hs : s.Optimal (fun i => (√r)⁻¹ • x i) c)
    (hr : 0 < r) (hc : 1 < c) {a : α} (ha : 0 < s.weight.prob a) :
    ClassBounds x r c (s.post a) := by
  have h : NoGain (fun i => (√r)⁻¹ • x i) c (s.post a) := hs.noGain ha
  exact ⟨h, h.sdpi hc, h.correlation hc, h.mgf_scaled hc hr, h.covariance_scaled hc hr⟩

/-- All positive classes of any maximizing label satisfy the bounds.
A maximizer with at most one more class than input symbols suffices. -/
theorem exists_label (x : ι → E) (p : Law ι) (hr : 0 < r) (hc : 1 < c) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α),
      Fintype.card α ≤ Fintype.card ι + 1 ∧ s.Optimal (fun i => (√r)⁻¹ • x i) c ∧
      (∀ a, 0 < s.weight.prob a) ∧ ∀ a, ClassBounds x r c (s.post a) := by
  obtain ⟨α, _, s, hk, hs, ha, _⟩ := exists_optimal_card (fun i => (√r)⁻¹ • x i) c p
  exact ⟨α, inferInstance, s, hk, hs, ha, fun a => hs.classBounds hr hc (ha a)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional version of the maximizing label lemma. All three
probability tables are measurable in the prior observation. Optimality
also holds against general measurable posterior laws by
`Split.Optimal.integral`. -/
theorem exists_measurable_label (x : ι → E) (p : Ω → Law ι)
    (hp : Measurable (fun ω => (p ω).prob)) (hr : 0 < r) (hc : 1 < c) :
    ∃ (s : ∀ ω, Split (p ω) (Fin (Fintype.card ι + 1)))
      (k : Ω → ι → Law (Fin (Fintype.card ι + 1))),
      Measurable (fun ω i => (k ω i).prob) ∧
      Measurable (fun ω => (s ω).weight.prob) ∧
      Measurable (fun ω a => ((s ω).post a).prob) ∧
      (∀ ω i a, (p ω).prob i * (k ω i).prob a =
        (s ω).weight.prob a * ((s ω).post a).prob i) ∧
      (∀ ω, (s ω).Optimal (fun i => (√r)⁻¹ • x i) c) ∧
      ∀ ω a, 0 < (s ω).weight.prob a → ClassBounds x r c ((s ω).post a) := by
  obtain ⟨s, hw, hq, hs, _⟩ := exists_measurable_optimal (fun i => (√r)⁻¹ • x i) c p hp
  exact ⟨s, fun ω => (s ω).draw, Measurable.of_eval fun i => Measurable.of_eval fun a =>
    measurable_draw s hp hw hq i a, hw, hq, fun ω => (s ω).draw_joint, hs,
    fun ω _ ha => Split.Optimal.classBounds (hs ω) hr hc ha⟩

end Six.Label
