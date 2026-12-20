import Six.WeakPartnerRealHeat
import Six.CrossWeakPlans

/-! The terminal loss pays for one Gaussian partner of the entire high
observation. Both blocks are coupled together after adding the last
independent increment. -/

noncomputable section
namespace Six.WeakPartnerReal

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs Real
  AngleGeometry AngleBridge CrossWeak Comparison
open scoped ENNReal

variable {m n : ℕ}

theorem transport (μ : Measure (Space m)) [IsProbabilityMeasure μ] {q D : ℝ}
    (hq : 0 < q) (hD : 0 ≤ D) (hk : klDiv μ (normal m q) ≤ ENNReal.ofReal (D/2)) :
    Partner μ q (q * D) := by
  obtain ⟨ρ,hρ,hx,hy,hc⟩ := VectorTransport.coupling μ hq
  have he : (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖^2) ∂ρ) ≤ ENNReal.ofReal (q * D) := by
    refine (hc.trans (mul_le_mul_right hk _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*q)]
    congr 1
    ring
  have hn : 0 ≤ᵐ[ρ] (fun z => ‖z.1 - z.2‖^2) := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun z => ‖z.1 - z.2‖^2) ρ :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt he ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq.le hD)] at he
  exact ⟨ρ,hρ,hx,hy,hi,he⟩

theorem terminal_partner (f : Fin m ↪ Fin n) (b : Heats)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] (hi : Integrable (fun z => ‖z‖^2) μ) :
    Partner ((heat μ 1 2).map (project f b))
      (3 * exp 1 * b.ell) (9 * AngleBridge.terminal μ) := by
  let : IsProbabilityMeasure ((heat μ 1 2).map (project f b)) :=
    (Measure.isProbabilityMeasure_map_iff (project_meas f b).aemeasurable).mpr inferInstance
  have hD : 0 ≤ AngleBridge.terminal μ := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  have hq : 0 < 3 * exp 1 * b.ell := mul_pos (by positivity) b.ell_pos
  obtain ⟨ρ,hρ,hx,hy,hi',hc⟩ := transport _ hq hD (project_bound f b μ hi)
  have he : 3 * exp 1 * b.ell ≤ 9 := by linarith only [(ell_bounds b).2]
  exact ⟨ρ,hρ,hx,hy,hi',hc.trans (mul_le_mul_of_nonneg_right he hD)⟩

end Six.WeakPartnerReal

