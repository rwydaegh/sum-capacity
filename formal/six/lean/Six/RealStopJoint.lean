import Six.RealStopPilot
import Six.RealStopPrice
import Six.RealStopSplit

/-! Initial comparison functional of a full joint heat reading.
The pilot cross entropy depends only on the two kept powers. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Real Comparison
  PhasePrice MeanDegrade

variable {n l r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats)
    {δ : ℝ} (hv : Valid v δ)
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Measure Λ} [IsProbabilityMeasure η]
    (U : Ω → Space (MeanDegrade.count d w i)) (L : Ω → Space l) {Y : Ω → Space r}

local notation "a" => MeanDegrade.count d w i
local notation "R" => oldVariance k v
local notation "T" => KL v.g v.p + k.θ

variable {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (Space n))
    (σ : Space n ≃ᵐ (Space (MeanDegrade.count d w i) × Space l) × Space r)

def pilotCross (J : Measure (Space n)) :=
  crossTerm a R (∫ z, ‖(σ z).1.1‖^2 ∂J) +
    crossTerm l T (∫ z, ‖(σ z).1.2‖^2 ∂J)

include hv in
theorem joint_psi (hu : Measurable U) (hl : Measurable L) (hy : Measurable Y)
    (hi : MemLp Y 2 μ)
    (hσ : (volume : Measure (Space n)).map σ = (volume.prod volume).prod volume)
    (hn : (a : ℝ) + l + r = n)
    {X : Λ → Space n} (S : κ → ℝ) (hs : ∀ j, 0 < S j)
    (hx : Measurable X) (hj : MemLp X 2 η)
    (h : ((readingLaw e S η X).map σ).map MeasurableEquiv.prodAssoc =
      MeanDegrade.initialLaw d w i k v b μ U L Y)
    (ha : Integrable (fun z => ‖(σ z).1.1‖^2) (readingLaw e S η X))
    (hc : Integrable (fun z => ‖(σ z).1.2‖^2) (readingLaw e S η X))
    (z : Observation) :
    (MeanDegrade.initial d w i k v b μ U L Y z).ψ₀ =
      RealFlow.H e η X S - n - pilotCross d w i k v σ (readingLaw e S η X) := by
  let J := readingLaw e S η X
  have hm : Measurable (fun z : Λ × Space n => X z.1 + HeatBlocks.rootMap e S z.2) :=
    (hx.comp measurable_fst).add ((HeatBlocks.rootMap e S).continuous.measurable.comp measurable_snd)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (J.map σ) :=
    (Measure.isProbabilityMeasure_map_iff σ.measurable.aemeasurable).mpr inferInstance
  have ht : 0 < (T) :=
    add_pos_of_pos_of_nonneg (add_pos hv.hp (mul_pos hv.hg (add_pos one_pos hv.hp))) k.θ_nonneg
  have hr := old_pos k v hv
  obtain ⟨hmarg,he⟩ := initial_psi d w i k v b μ U L Y (J.map σ) hu hl hy h z
  obtain ⟨hv',hV⟩ := marginal_entropy hy hi (d_pos b)
  rw [← hmarg] at hv' hV
  obtain ⟨h₁,h₂⟩ := pilot_loss hr ht (X := fun z => (σ z).1) ha hc
  have hρ : pilotReference d w i k v l = (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (pilotPdf R T z)) := pilot_density hr ht a l
  have hg := split_psi σ hσ (finite_reading e S hs hx hj) hv'
    (pilot_meas _ _) (pilot_pos hr ht) hρ h₁
  rw [h₂] at hg
  rw [he,hV,flow_law e S hs hx hj, show Module.finrank ℝ (Space n) = n by simp [Space],pilotCross]
  unfold J
  linear_combination hg - (1 + log (2 * π)) * hn

end Six.EntranceReal.Stop
