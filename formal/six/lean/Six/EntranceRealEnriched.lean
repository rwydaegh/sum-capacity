import Six.EntranceRealExtra
import Six.EntranceRealResidual

/-! One enriched experiment provides a posterior at every heat, a
joint-law witness for the two disclosures, and the original row powers. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Entropy
  Letters.Channel Comparison Comparison.TwoRows HighExtras
open scoped ENNReal ProbabilityTheory

variable {ι κ Ω W : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n l m : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (L : W → Ω) (I : W → ι)
    (X : W → Space l) (Y : W → Space m)
    (k : Constants)

abbrev Enlarged (Ω : Type) (l m : ℕ) := (Ω × Space l) × Space m

structure Enriched where
  ν : Measure (Enlarged Ω l m)
  prob : IsProbabilityMeasure ν
  preserved : MeasurePreserving (fun z => z.1.1) ν a.μ
  p : Enlarged Ω l m → Law ι
  hp : Measurable (fun z => (p z).prob)
  old : a.Tagged μ L I
  joint : (a.refine p preserved hp).Tagged (HighExtras.pair μ l m k.θ)
    (tag L X Y) (fun z => I z.1.1)

attribute [instance] Enriched.prob

theorem enriched [StandardBorelSpace ι] (ha : a.Tagged μ L I) (hx : Measurable X) (hy : Measurable Y) :
    Nonempty (a.Enriched μ L I X Y k) := by
  let : Nonempty ι := Nonempty.map I (nonempty_of_isProbabilityMeasure μ)
  obtain ⟨ν,hν,hR,p,hp,hn⟩ := a.enrich μ ha hx hy k.θ
  exact ⟨⟨ν,hν,hR,p,hp,ha,hn⟩⟩

namespace Enriched

variable {a μ L I X Y k} (h : a.Enriched μ L I X Y k)

def refinement : Refinement a (Enlarged Ω l m) :=
  a.augmented h.preserved h.p h.hp

theorem power (r : Bool) : h.refinement.full.inputPower r = a.inputPower r :=
  a.extra_power μ h.preserved h.p h.hp h.old h.joint r

def price (T : κ → ℝ) {f : Frame} {j : Row}
    (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω‖^2) μ)
    (h₁ : (∫ ω, ‖X ω‖^2 ∂μ) ≤ j.eB)
    (h₂ : (∫ ω, ‖Y ω‖^2 ∂μ) ≤ 2*k.θ*f.B + 2*j.eB) :
    h.refinement.Release T k f j :=
  a.release μ h.preserved h.p h.hp T h.old hx hy h.joint hi hj h₁ h₂

end Enriched
end Six.EntranceReal.Classes
