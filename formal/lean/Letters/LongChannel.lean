import Letters.GaussianInputs
import Letters.JointRates
import Letters.ListOutput
import Letters.MarkedEntropy

/-! The three phases of the long letter are admissible channel laws.
The public list is part of the time-sharing state. The rate split is
chosen after integrating over the list and both Gaussian phases. -/

noncomputable section

namespace Letters.Channel

open Filter Real Averaging Comparison Separation Scaling IndexRate

variable {a b g σ τ : ℝ} {k n : ℕ}

theorem marked_witness (hn : 0 < n) (hg : 0 < g) (hs : 0 < s k n)
    (hv : 0 < w g k n) (hp : w g k n < P k n) (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    ∃ z ∈ laws (σ * √g) (τ * √g) n, Feasible z (P k n) (Q k n) ∧
      Admission.Covers (average z) (MarkedRows.row g k n) := by
  let : Nonempty (Index k n) := ⟨⟨0, pow_pos hn (k-1)⟩⟩
  exact MarkedScheme.realize hn hg hv hp hσ hτ
    (MarkedEntropy.first_row hn hv (σ * √g) σ (Q k n)).2
    (MarkedEntropy.second_residual hn hv hg hτ σ (Q k n)).2
    (MarkedScheme.rate₁ hn hg hs hv hσ)
    (MarkedScheme.rate₂ hn hg hv hp hσ hτ)
    (MarkedScheme.list_output₁ hn hg hv hp hσ)
    (MarkedScheme.list_output₂ hn hg hv hp hσ hτ)

theorem admits (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1) :
    Admission.Admits (laws a b) g := by
  refine admits_of_phases hg hg1 (GaussianInputs.base ha hb) (GaussianInputs.rev ha hb hg1) ?_
  have hσ : (a / √g)^2 = 1 := by rw [div_pow, ha, sq_sqrt hg.le, div_self hg.ne']
  have hτ : (b / √g)^2 = 1 := by rw [div_pow, hb, sq_sqrt hg.le, div_self hg.ne']
  filter_upwards [eventually_ge_atTop 3] with k hk
  filter_upwards [large hk, private_noise hk hg, eventually_gt_atTop 0] with n hl hw hn
  have hh := marked_witness hn hg (Detection.signal hl).1 hw.1 hw.2.1 hσ hτ
  rwa [div_mul_cancel₀ _ (sqrt_pos.mpr hg).ne', div_mul_cancel₀ _ (sqrt_pos.mpr hg).ne'] at hh

/-- Proposition 3 for the Gaussian channel, with no phase or row hypotheses. -/
theorem long_estimate (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1) :
    LongEstimate (value (laws a b)) g :=
  Admission.long_estimate hg hg1 (admits ha hb hg hg1)

end Letters.Channel
