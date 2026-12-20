import Six.HighDouble
import Six.HotPartner

/-! # A Gaussian residual independent of the two extra readings

The coupling retains the original experiment. It can therefore
be used with any realization of the disclosed readings, including
a realization that retains the whole transmitted word.
-/

noncomputable section
namespace Six.HighExtras

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
open scoped ENNReal ProbabilityTheory

variable {Ω A κ : Type} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) (T : κ → ℝ)
    {S : Ω → A} {V : Ω → Space n} {b D : ℝ}

theorem partner (hs : Measurable S) (hv : Measurable V)
    (ht : ∀ i, 0 < T i) (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : 0 ≤ D)
    (h : 2 * loss μ (HeatBlocks.gaussian e T) S V ≤ ENNReal.ofReal D) :
    ∃ K : Kernel Ω (Space n), IsMarkovKernel K ∧
      MeasurePreserving Prod.fst (μ ⊗ₘ K) μ ∧
      MeasurePreserving (fun z : Ω × Space n => (S z.1,z.2)) (μ ⊗ₘ K)
        ((μ.map S).prod (HeatBlocks.gaussian e T)) ∧
      Integrable (fun z => ‖V z.1-z.2‖^2) (μ ⊗ₘ K) ∧
      (∫ z, ‖V z.1-z.2‖^2 ∂μ ⊗ₘ K) ≤ b * D := by
  let X (z : Ω) := (S z,V z)
  have hx : Measurable X := hs.prodMk hv
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  rw [loss_eq _ _ hs hv] at h
  obtain ⟨L,hL,hp,hi,hc⟩ := FineBlock.partner e T (μ.map X) ht hub hb h hd
  have he := LowTransport.lift_kernel (P := μ) hx L
  have hf : (μ.map X).fst = μ.map S := Measure.fst_map_prodMk hs hv
  rw [hf] at hp
  have hh : MeasurePreserving (fun z : (A × Space n) × Space n => (z.1.1,z.2))
      (μ.map X ⊗ₘ L) ((μ.map S).prod (HeatBlocks.gaussian e T)) :=
    ⟨measurable_fst.fst.prodMk measurable_snd,hp⟩
  exact ⟨L.comap X hx,inferInstance,⟨measurable_fst,Measure.fst_compProd _ _⟩,
    hh.comp he,he.integrable_comp_of_integrable hi,
    (he.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le hc⟩

end Six.HighExtras
