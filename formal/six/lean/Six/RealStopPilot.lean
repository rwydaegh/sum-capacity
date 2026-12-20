import Six.MeanDegradeInitial

/-! The two kept blocks on the entrance path form the first coordinate
of a joint reading. The initial comparison lists them separately.
Regrouping them preserves the divergence and the active marginal. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  Real Comparison PhasePrice MeanDegrade
open scoped ENNReal

variable {n l r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Space (count d w i)) (L : Ω → Space l) (Y : Ω → Space r)

local notation "a" => MeanDegrade.count d w i
local notation "G" => normal r b.d
local notation "ν" => μ.prod G
local notation "t" => v.g*(1-k.θ)
local notation "W" => SyncJoin.side Y
local notation "U" => L ∘ (Prod.fst : Ω × Space r → Ω)
local notation "B" => (A ∘ (Prod.fst : Ω × Space r → Ω))

def pilotReference (l : ℕ) :=
  (normal a (oldVariance k v)).prod (normal l (KL v.g v.p + k.θ))

instance pilotReference_prob : IsProbabilityMeasure (pilotReference d w i k v l) := by
  unfold pilotReference
  infer_instance

omit [IsProbabilityMeasure μ] in
theorem active_marginal (ha : Measurable A) (hl : Measurable L) (hy : Measurable Y) :
    (initialLaw d w i k v b μ A L Y).snd.snd = (ν).map W := by
  have hw := SyncJoin.side_meas hy
  have hu : Measurable (U) := hl.comp measurable_fst
  have hz := extend_meas hw hu
  have hb : Measurable ((B) ∘ (Prod.fst : (Ω × Space r) × Space l → Ω × Space r)) :=
    (ha.comp measurable_fst).comp measurable_fst
  erw [initialLaw, MeanDegrade.extend, Measure.snd_map_prodMk
    ((hb.comp measurable_fst).add measurable_snd) (hz.comp measurable_fst)]
  change ((((ν).prod (normal l t)).prod (normal a v.g)).map
    ((fun z : (Ω × Space r) × Space l => ((U) z.1 + z.2, W z.1)) ∘ Prod.fst)).snd = _
  erw [← Measure.map_map hz measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.snd_map_prodMk ((hu.comp measurable_fst).add measurable_snd) (hw.comp measurable_fst)]
  rw [← Measure.map_map hw measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

variable (J : Measure ((Space (MeanDegrade.count d w i) × Space l) × Space r)) [IsProbabilityMeasure J]

theorem initial_psi (ha : Measurable A) (hl : Measurable L) (hy : Measurable Y)
    (hJ : J.map MeasurableEquiv.prodAssoc = initialLaw d w i k v b μ A L Y)
    (o : Observation) :
    J.snd = (ν).map W ∧
    (MeanDegrade.initial d w i k v b μ A L Y o).ψ₀ =
      SyncJoin.H μ (SyncJoin.units (fun _ => b.d) Y) + (∑ _ : Fin r, log b.d) -
        2 * (klDiv J ((pilotReference d w i k v l).prod J.snd)).toReal := by
  have hs : J.snd = (ν).map W := by
    rw [← active_marginal d w i k v b μ A L Y ha hl hy, ← hJ,
      Measure.snd, Measure.snd, Measure.snd, Measure.map_map measurable_snd
        MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map measurable_snd (measurable_snd.comp MeasurableEquiv.prodAssoc.measurable)]
    rfl
  refine ⟨hs,?_⟩
  have hr : ((pilotReference d w i k v l).prod J.snd).map MeasurableEquiv.prodAssoc =
      (normal a (oldVariance k v)).prod (initialRef k v b μ Y l) := by
    rw [hs]
    exact (measurePreserving_prodAssoc _ _ _).map_eq
  rw [kl_rearrange J _ MeasurableEquiv.prodAssoc,hJ,hr]
  rfl

end Six.EntranceReal.Stop
