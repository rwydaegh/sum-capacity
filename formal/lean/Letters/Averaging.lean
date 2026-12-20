import Letters.Price
import Letters.Rows
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The public probability measure weights channel uses. State powers and rows
are already per channel use. A single split is chosen after all eight integrals.
A family of schemes may vary the public space as well as the state laws. -/

noncomputable section

namespace Letters.Averaging

open MeasureTheory Price

universe u

/-- The state laws enter through their integrable rows and power functions.
The family used below specifies which such data the channel permits. -/
structure Scheme where
  Ω : Type u
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  x : Ω → Rows
  p : Ω → ℝ
  q : Ω → ℝ
  int_p : Integrable p μ
  int_q : Integrable q μ
  int_a₁ : Integrable (fun h => (x h).a₁) μ
  int_b₁ : Integrable (fun h => (x h).b₁) μ
  int_c₁ : Integrable (fun h => (x h).c₁) μ
  int_d₁ : Integrable (fun h => (x h).d₁) μ
  int_a₂ : Integrable (fun h => (x h).a₂) μ
  int_b₂ : Integrable (fun h => (x h).b₂) μ
  int_c₂ : Integrable (fun h => (x h).c₂) μ
  int_d₂ : Integrable (fun h => (x h).d₂) μ

attribute [instance] Scheme.space Scheme.prob

def average (s : Scheme) : Rows :=
  ⟨∫ h, (s.x h).a₁ ∂s.μ, ∫ h, (s.x h).b₁ ∂s.μ,
   ∫ h, (s.x h).c₁ ∂s.μ, ∫ h, (s.x h).d₁ ∂s.μ,
   ∫ h, (s.x h).a₂ ∂s.μ, ∫ h, (s.x h).b₂ ∂s.μ,
   ∫ h, (s.x h).c₂ ∂s.μ, ∫ h, (s.x h).d₂ ∂s.μ⟩

def Feasible (s : Scheme) (P Q : ℝ) : Prop :=
  (∫ h, s.p h ∂s.μ) ≤ P ∧ (∫ h, s.q h ∂s.μ) ≤ Q

def Pointwise (s : Scheme) (g η P Q U a b cost : ℝ) : Prop :=
  ∀ᵐ h ∂s.μ, F g η Q (s.x h).S (s.x h).T (s.x h).D ≤
    4 * U + a * (s.p h - P) + b * (s.q h - Q) - cost

variable {s : Scheme} {g η P Q U a b cost R : ℝ}

/-- Convert the conclusion of Price.certificate into the units used in
Pointwise. E bounds the combined error relative to δ = Q/P. -/
theorem unscale {S T D Λ εp εt εc E : ℝ} (hQ : 0 < Q)
    (h : Q * (F g η Q S T D - Λ) ≤
      -(4 * C g / (1 + η)) * (Q / P) + (εp - γ g η * εt + m g η * εc))
    (herr : εp - γ g η * εt + m g η * εc ≤ E * (Q / P)) :
    F g η Q S T D ≤ Λ - (4 * C g / (1 + η) - E) / P := by
  apply (mul_le_mul_iff_right₀ hQ).mp
  linear_combination h + herr

/-- Integrating the three rows commutes with the fixed price. -/
theorem integral_price (s : Scheme) (g η Q : ℝ) :
    (∫ h, F g η Q (s.x h).S (s.x h).T (s.x h).D ∂s.μ) =
      F g η Q (average s).S (average s).T (average s).D := by
  have hS : Integrable (fun h => (s.x h).S) s.μ := s.int_d₁.add s.int_a₂
  have hT : Integrable (fun h => (s.x h).T) s.μ := s.int_d₂.add s.int_a₁
  have hD : Integrable (fun h => (s.x h).D) s.μ := s.int_c₁.add s.int_c₂
  simp only [F_eq]
  have hs := hS.const_mul (1 - (γ g η + m g η) / Q)
  have ht := hT.const_mul (1 + γ g η / Q)
  have hd := hD.const_mul (m g η / Q)
  rw [integral_add (hs.fun_add ht) hd, integral_add hs ht]
  simp only [integral_const_mul, Rows.S, Rows.T, Rows.D, average,
    integral_add s.int_d₁ s.int_a₂, integral_add s.int_d₂ s.int_a₁,
    integral_add s.int_c₁ s.int_c₂]

theorem average_price_le (hpow : Feasible s P Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Pointwise s g η P Q U a b cost) :
    F g η Q (average s).S (average s).T (average s).D ≤ 4 * U - cost := by
  have hS : Integrable (fun h => (s.x h).S) s.μ := s.int_d₁.add s.int_a₂
  have hT : Integrable (fun h => (s.x h).T) s.μ := s.int_d₂.add s.int_a₁
  have hD : Integrable (fun h => (s.x h).D) s.μ := s.int_c₁.add s.int_c₂
  have hf : Integrable (fun h => F g η Q (s.x h).S (s.x h).T (s.x h).D) s.μ := by
    simp only [F_eq]
    exact ((hS.const_mul _).add (hT.const_mul _)).add (hD.const_mul _)
  have hu : Integrable (fun _ => 4 * U) s.μ := integrable_const _
  have hp := (s.int_p.sub' (integrable_const P)).const_mul a
  have hq := (s.int_q.sub' (integrable_const Q)).const_mul b
  rw [← integral_price]
  refine (integral_mono_ae hf (((hu.fun_add hp).fun_add hq).sub' (integrable_const cost)) h).trans ?_
  rw [integral_sub ((hu.fun_add hp).fun_add hq) (integrable_const cost),
    integral_add (hu.fun_add hp) hq, integral_add hu hp, integral_const_mul a, integral_const_mul b,
    integral_sub s.int_p (integrable_const P), integral_sub s.int_q (integrable_const Q)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hpow.1),
    mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hpow.2)]

/-- This step also covers any formulation supplying only the three sum bounds. -/
theorem sum_le {y : Rows} (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η)
    (hQ : |γ g η| + m g η < Q)
    (hS : 2 * R ≤ y.S) (hT : 2 * R ≤ y.T) (hD : 2 * R ≤ y.D)
    (hf : F g η Q y.S y.T y.D ≤ 4 * U - cost) : R ≤ U - cost / 4 := by
  obtain ⟨hs, ht, hd⟩ := weights_pos hg hg1 hη hQ
  rw [F_eq] at hf
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS hs.le)
    (mul_le_mul_of_nonneg_left hT ht.le)) (mul_le_mul_of_nonneg_left hD hd.le)
  rw [← add_mul, ← add_mul, weights_sum] at h
  linarith only [h.trans hf]

theorem allows_le {r : Rates} (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η)
    (hQ : |γ g η| + m g η < Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpow : Feasible s P Q) (h : Pointwise s g η P Q U a b cost)
    (hr : (average s).Allows r) : r.sum ≤ U - cost / 4 :=
  sum_le hg hg1 hη hQ hr.sum_le_S hr.sum_le_T hr.sum_le_D (average_price_le hpow ha hb h)

def region (laws : Set Scheme) (P Q : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ s ∈ laws, Feasible s P Q ∧ ∃ r : Rates, (average s).Allows r ∧ r.pair = z}

def H (laws : Set Scheme) (P Q : ℝ) : ℝ :=
  sSup ((fun z : ℝ × ℝ => z.1 + z.2) '' closure (region laws P Q))

variable {laws : Set Scheme}

theorem closure_le (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η)
    (hQ : |γ g η| + m g η < Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s ∈ laws, Feasible s P Q → Pointwise s g η P Q U a b cost)
    {z : ℝ × ℝ} (hz : z ∈ closure (region laws P Q)) : z.1 + z.2 ≤ U - cost / 4 := by
  have hsub : region laws P Q ⊆ {w : ℝ × ℝ | w.1 + w.2 ≤ U - cost / 4} := by
    rintro _ ⟨s, hs, hp, r, hr, rfl⟩
    change r.pair.1 + r.pair.2 ≤ _
    rw [Rates.pair_sum]
    exact allows_le hg hg1 hη hQ ha hb hp (h s hs hp) hr
  exact closure_minimal hsub
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const) hz

theorem H_le (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η)
    (hQ : |γ g η| + m g η < Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s ∈ laws, Feasible s P Q → Pointwise s g η P Q U a b cost)
    (hne : (region laws P Q).Nonempty) : H laws P Q ≤ U - cost / 4 := by
  refine csSup_le (hne.closure.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact closure_le hg hg1 hη hQ ha hb h hz

end Letters.Averaging
