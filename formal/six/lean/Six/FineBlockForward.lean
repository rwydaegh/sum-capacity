import Six.FineBlockDegrade

/-! A diagonal Gaussian partner for the residual of an arbitrary
standard Borel label. The partner is independent of the label. Restoring
the class mean changes neither the displacement nor its transport cost. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation HeatBlocks
open scoped ENNReal ProbabilityTheory

variable {α κ : Type} [MeasurableSpace α] [Fintype κ] {n : ℕ}
    (e : OrthonormalBasis κ ℝ (Space n)) (T : κ → ℝ)
    (μ : Measure (α × Space n)) [IsProbabilityMeasure μ]
    {b D h w : ℝ}

/-- The residual divergence in doubled nats, with the label retained. -/
def divergence := 2 * klDiv μ (μ.fst.prod (HeatBlocks.gaussian e T))

/-- The output is stored before the label, as in ListIndex.info. -/
def restore (m : α → Space n) := μ.map (fun z => (m z.1 + z.2,z.1))

theorem partner (ht : ∀ i, 0 < T i) (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : divergence e T μ ≤ ENNReal.ofReal D) (hd' : 0 ≤ D) :
    ∃ K : Kernel (α × Space n) (Space n), IsMarkovKernel K ∧
      (μ ⊗ₘ K).map (fun p => (p.1.1,p.2)) = μ.fst.prod (HeatBlocks.gaussian e T) ∧
      Integrable (fun z => ‖z.1.2 - z.2‖^2) (μ ⊗ₘ K) ∧
      (∫ z, ‖z.1.2 - z.2‖^2 ∂(μ ⊗ₘ K)) ≤ b * D := by
  let L : Space n ≃L[ℝ] Space n := ContinuousLinearEquiv.equivOfInverse
    (rootMap e T) (inverseRoot e T) (inv_rootMap e T ht) (rootMap_inv e T ht)
  obtain ⟨K,hK,hl,hcost⟩ := VectorTransport.draw μ L
  have he (y : Space n) :
      ENNReal.ofReal (‖y‖^2) ≤ ENNReal.ofReal b * ENNReal.ofReal (‖L.symm y‖^2) := by
    rw [← ENNReal.ofReal_mul hb]
    have h : ‖L (L.symm y)‖^2 ≤ b * ‖L.symm y‖^2 := root_sq_le e T ht hub _
    rw [L.apply_symm_apply] at h
    exact ENNReal.ofReal_le_ofReal h
  have hc : (∫⁻ z, ENNReal.ofReal (‖z.1.2 - z.2‖^2) ∂(μ ⊗ₘ K)) ≤ ENNReal.ofReal (b*D) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal b * ENNReal.ofReal (‖L.symm (z.1.2-z.2)‖^2) ∂(μ ⊗ₘ K) :=
        lintegral_mono fun z => he (z.1.2-z.2)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hb]
        exact mul_le_mul_right (hcost.trans hd) _
  have hm : Measurable (fun z : (α × Space n) × Space n => ‖z.1.2-z.2‖^2) := by fun_prop
  have hn : ∀ᵐ z ∂(μ ⊗ₘ K), 0 ≤ ‖z.1.2-z.2‖^2 := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun z => ‖z.1.2-z.2‖^2) (μ ⊗ₘ K) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hc ENNReal.ofReal_lt_top)⟩
  refine ⟨K,hK,hl,hi,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb hd'), ofReal_integral_eq_lintegral_ofReal hi hn]
  exact hc

end Six.FineBlock
