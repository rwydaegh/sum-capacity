import Six.PilotClean
import Six.FineBlockDisintegrate
import Letters.Fano

/-! A common uniform reference converts the two finite conditional
divergences into prior and posterior discrete entropies. The reference
puts positive mass on every symbol, including unused symbols. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Entropy MeasureTheory ProbabilityTheory InformationTheory Label Real Finset
open scoped ENNReal ProbabilityTheory

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] (p : Law ι)

local notation "Q" => Fano.uniform ι

omit [Nonempty ι] in
private theorem finite_atom (i : ι) :
    (Q) {i} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  simp [Fano.uniform]

omit [Nonempty ι] in
private theorem uniform_ac : p.dist ≪ Q := by
  intro s hs
  have he : s = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have h : (Q) {i} ≤ 0 := (measure_mono (Set.singleton_subset_iff.mpr hi)).trans_eq hs
    rw [finite_atom] at h
    exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).not_ge h
  rw [he,measure_empty]

private theorem mass_likelihood (i : ι) :
    p.prob i * llr p.dist Q i = p.prob i * log (Fintype.card ι) - negMulLog (p.prob i) := by
  classical
  have hp : p.dist {i} = ENNReal.ofReal (p.prob i) := by
    simp [Law.dist,Set.indicator,Set.mem_singleton_iff]
  have ha := Measure.setLIntegral_rnDeriv (uniform_ac p) {i}
  rw [lintegral_singleton,finite_atom,hp] at ha
  have hb := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (p.nonneg i)] at hb
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hd : (p.dist.rnDeriv Q i).toReal = p.prob i * Fintype.card ι :=
    (div_eq_iff hc).mp (by rwa [div_eq_mul_inv])
  change p.prob i * log (p.dist.rnDeriv Q i).toReal = _
  rw [hd,negMulLog_def]
  by_cases h : p.prob i = 0
  · simp [h]
  rw [log_mul h hc]
  ring

theorem finite_divergence :
    klDiv p.dist Q ≠ ∞ ∧ (klDiv p.dist Q).toReal = log (Fintype.card ι) - disc p.prob := by
  refine ⟨klDiv_ne_top (uniform_ac p) Integrable.of_finite,?_⟩
  rw [toReal_klDiv_of_measure_eq (uniform_ac p) (by simp),Law.integral_dist]
  simp only [smul_eq_mul,mass_likelihood,sum_sub_distrib,← sum_mul,p.total,one_mul,disc]

theorem finite_posterior {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (K : Kernel Ω ι) [IsMarkovKernel K]
    (P : Ω → Law ι) (hk : ∀ z, K z = (P z).dist)
    (hp : Measurable (fun z => (P z).prob)) :
    klDiv (ν ⊗ₘ K) (ν.prod Q) ≠ ∞ ∧
      (klDiv (ν ⊗ₘ K) (ν.prod Q)).toReal =
        log (Fintype.card ι) - ∫ z, disc (P z).prob ∂ν := by
  have hi := Label.integrable_posterior ν P hp continuous_disc.continuousOn
  let c := log (Fintype.card ι)
  have hn (z) : 0 ≤ c - disc (P z).prob :=
    (finite_divergence (P z)).2 ▸ ENNReal.toReal_nonneg
  have hi' : Integrable (fun z => c - disc (P z).prob) ν := (integrable_const c).sub hi
  have he : klDiv (ν ⊗ₘ K) (ν.prod Q) =
      ENNReal.ofReal (∫ z, c - disc (P z).prob ∂ν) := by
    rw [← Measure.compProd_const,FineBlock.conditional_kl,
      ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
    refine lintegral_congr fun z => ?_
    unfold c
    rw [Kernel.const_apply,hk,← (finite_divergence (P z)).2,
      ENNReal.ofReal_toReal (finite_divergence (P z)).1]
  rw [he,ENNReal.toReal_ofReal (integral_nonneg hn),
    integral_sub (integrable_const c) hi,integral_const,probReal_univ,one_smul]
  exact ⟨ENNReal.ofReal_ne_top,rfl⟩

end Six.OutputSecond
