import Six.HighInputs

/-! # The physical residual coupled to an independent Gaussian -/
noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "B" => highAxis d w (!j)
local notation "X" => axes x B ∘ AngleTerminal.Experiment.msg e
local notation "I" => active d w (!j)

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)

local notation "l" => Fintype.card (I ⊕ Fin 0)
local notation "q" => Design.dimV F
local notation "μ" => T.sample h

def withReadings := HighExtras.pair μ l l k.θ

instance withReadings_prob : IsProbabilityMeasure (T.withReadings h) := by
  unfold withReadings
  infer_instance

abbrev TestPoint := (((e).Ω × Space q) × Space l) × Space l

def observed (L : (e).Ω → Tag x F) (noiseMap : (e).Ω → Space n) :=
  HighExtras.tag (L ∘ Prod.fst) (T.weakError ∘ Prod.fst)
    (T.rotated noiseMap ∘ Prod.fst) (Ω := (e).Ω × Space q)

set_option maxHeartbeats 600000 in
theorem coupled_residual {noiseMap : T.disclosure.experiment.Ω → Space n} (f : Frame) (hg : 0 < v.g)
    (hb : i.eB = T.disclosure.residualPower B) (hf : f.B = Frames.B d w)
    (hz : MeasurePreserving noiseMap (e).law (stdGaussian (Space n))) :
    ∃ (L : (e).Ω → Tag x F) (K : Kernel T.TestPoint (Space q)),
      Measurable L ∧ (e).labels = MeasurableSpace.comap L inferInstance ∧ IsMarkovKernel K ∧
      MeasurePreserving Prod.fst (T.withReadings h ⊗ₘ K) (T.withReadings h) ∧
      MeasurePreserving (fun w => (T.observed L noiseMap w.1,w.2)) (T.withReadings h ⊗ₘ K)
        (((T.withReadings h).map (T.observed L noiseMap)).prod (warmRef x F h.r)) ∧
      Integrable (fun u => ‖T.shifted u.1.1.1-u.2‖^2) (T.withReadings h ⊗ₘ K) ∧
      (∫ u, ‖T.shifted u.1.1.1-u.2‖^2 ∂T.withReadings h ⊗ₘ K) ≤
        (v.g*v.r+h.r)*(h.W*Comparison.residual v i z+(k.θ⁻¹+2)*i.eB+2*k.θ*f.B) := by
  obtain ⟨L,hl,hlabels,he⟩ := T.law_of_shift h
  obtain ⟨hx,h₁⟩ := T.weak_energy
  obtain ⟨hy,h₂⟩ := T.rotated_cost hz
  have hp : MeasurePreserving Prod.fst μ (e).law :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have he₁ : (∫ u, ‖T.weakError u.1‖^2 ∂μ) ≤ i.eB :=
    (hp.hasLaw.integral_comp hx.aestronglyMeasurable).trans_le (h₁.trans hb.symm).le
  have he₂ : (∫ u, ‖T.rotated noiseMap u.1‖^2 ∂μ) ≤ 2*k.θ*f.B + 2*i.eB := by
    rw [hf,hb]
    exact (hp.hasLaw.integral_comp hy.aestronglyMeasurable).trans_le h₂
  obtain ⟨K,hK,hs⟩ := enlarged x k F T.s h μ f hg t.θ_pos
    (hl.comp measurable_fst) T.shifted_meas he (T.weakError_meas.comp measurable_fst)
    ((T.rotated_meas hz.measurable).comp measurable_fst)
    (hx.comp_fst _) (hy.comp_fst _) he₁ he₂
  exact ⟨L,K,hl,hlabels,hK,hs⟩

end Six.FrameClean.Table
