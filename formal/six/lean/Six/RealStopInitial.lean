import Six.RealStop
import Six.RealStopKL
import Six.RealStopPilot

/-! Identification of the endpoint with the initial comparison reading.
The conditional density is measured against the Gaussian pilot reference,
so the divergence of the pilot is already in its expected log loss. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  Real HeatBlocks Comparison Comparison.TwoRows Finset
open scoped ENNReal

variable {κ Ω Ξ A : Type} [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {r : ℕ} {D : Ξ → Space r}
    (o : Mixture.Observation ν D A) (e : OrthonormalBasis κ ℝ (Space r))
    (b : Heats) {ρ : Measure A} [IsProbabilityMeasure ρ]
    {Y : Ω → Space r}

omit [IsProbabilityMeasure ν] in
theorem output_meas : AEMeasurable (output o b) ν := by
  have ht : AEMeasurable (trial o) ν := o.replaced.aemeasurable
  exact ht.fst.prodMk (ht.snd.const_smul (√(2*b.d)))

instance output_probability : IsProbabilityMeasure (ν.map (output o b)) :=
  (Measure.isProbabilityMeasure_map_iff (output_meas o b)).mpr inferInstance

theorem output_psi (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (hν : o.ν = ρ.prod volume)
    (hs : (ν.map (output o b)).snd = (μ.prod (normal r b.d)).map (SyncJoin.side Y)) :
    SyncJoin.H μ (SyncJoin.units (fun _ => b.d) Y) + (∑ _ : Fin r, log b.d) -
        2 * (klDiv (ν.map (output o b)) (ρ.prod (ν.map (output o b)).snd)).toReal =
      psi o e b (r * (1 + log (2 * π))) := by
  have hd : 0 < b.d := mul_pos (exp_pos _) b.η_pos
  let S : κ → ℝ := fun _ => 2
  have hS : ∀ i, 0 < S i := fun _ => two_pos
  let X := scaled e S ∘ trial o
  let J := ν.map X
  have ht : HasLaw (trial o) ((ρ.prod volume).withDensity
      (fun z => ENNReal.ofReal (o.g z))) ν := by
    rw [← hν]
    exact o.replaced
  have hx := law e S hS ρ o.gm ht
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hj : J.map (lift A r hd) = ν.map (output o b) := by
    rw [show J = ν.map X from rfl, (lift A r hd).measurable.aemeasurable.map_map_of_aemeasurable
      (show AEMeasurable X ν from hx.aemeasurable)]
    congr 1
    funext w
    simp only [Function.comp_apply, lift_apply, X, scaled, trial, S, rootMap,
      FineRotation.diag_const, output, smul_smul, sqrt_mul two_pos.le, mul_comm (√b.d)]
  have he := entropy e S hS (Y := trial o) (g := o.g)
    (ae_of_all _ fun _ => positive o _) o.trial_int
  have hm : Measurable (fun z => -log (pdf e S o.g z)) :=
    (measurable_pdf e S o.gm).log.neg
  have hI : Integrable (fun z => -log (pdf e S o.g z)) J :=
    (integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable).mpr he.1
  have hE : 2 * (∫ z, -log (pdf e S o.g z) ∂J) =
      o.trialEntropy + ∑ _i : κ, log 2 := by
    rw [show J = ν.map (scaled e S ∘ trial o) from rfl,
      integral_map hx.aemeasurable hm.aestronglyMeasurable]
    exact he.2
  have h := (physical_psi hd hy hi (measurable_pdf e S o.gm)
    (pdf_pos e S hS (positive o)) (J := J) hx.map_eq (by rw [hj, hs]) hI).2
  rw [hj,hE] at h
  rw [psi,(output_entropy o e b).2,hs]
  have hc : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis e.toBasis]
    simp [Space]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,hc,
    log_mul two_pos.ne' hd.ne'] at h ⊢
  linarith only [h]

section Initial

variable {n l : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (f : Frame) (j : Row)
    {δ : ℝ} (hv : Valid v δ)
    (U : Ω → Space (MeanDegrade.count d w i)) (L : Ω → Space l)
    (p : Mixture.Observation ν D (Space (MeanDegrade.count d w i) × Space l))
    (row : κ → Bool)

include hv e in
theorem initial_stop (hc : Counts row f j) (hu : Measurable U) (hl : Measurable L)
    (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (hν : p.ν = (pilotReference d w i k v l).prod volume)
    (hJ : (ν.map (output p b)).map MeasurableEquiv.prodAssoc =
      MeanDegrade.initialLaw d w i k v b μ U L Y) (z : Observation) :
    (MeanDegrade.initial d w i k v b μ U L Y z).ψ₀ =
      phi p row k v b (r * (1 + log (2 * π))) +
        entropyShift k v f j b false + entropyShift k v f j b true := by
  obtain ⟨hs,he⟩ := initial_psi d w i k v b μ U L Y _ hu hl hy hJ z
  exact he.trans ((output_psi p e b hy hi hν hs).trans
    (hstop p e row k v f j b hv hc _))

end Initial
end Six.EntranceReal.Stop
