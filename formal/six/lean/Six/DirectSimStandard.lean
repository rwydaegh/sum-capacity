import Six.DirectSimPull

/-! The ambient formula on a realization of the original standard
Gaussian, with independent remaining noise in ((B,A/E),L) order. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel
  Comparison TerminalRows Real
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {a c t : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → x.I} {Z : Ω → Space n}

local notation "p" => Fintype.card (lowSet x d w j v)

theorem pull_standard (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : c^2*(v.g*v.r) ≤ t)
    (hp : MeasurePreserving (fun ω => (M ω,Z ω)) μ (x.p.dist.prod (stdGaussian (Space n)))) :
    (μ.prod ((noises d w j v k b 0 c t).prod (normal p (1-k.θ)))).map (fun z =>
      ((weakSignal d w j (x.X (M z.1)) + z.2.1.1,
        highSignal d w j a c (x.X (M z.1)) + highSignal d w j a 0 (√k.θ • Z z.1) + z.2.1.2),
        lowSignal d w j x v (x.X (M z.1)) + lowSignal d w j x v (√k.θ • Z z.1) + z.2.2)) =
      target d w j x v k b a c t := by
  have hn : MeasurePreserving (fun z : Space n => √k.θ • z)
      (stdGaussian (Space n)) (normal n k.θ) := ⟨measurable_id.const_smul (√k.θ),rfl⟩
  exact pull_target d w j x v k b (M := M) (Z := fun ω => √k.θ • Z ω) ha ht hc
    (((MeasurePreserving.id x.p.dist).prod hn).comp hp)

end Six.DirectSim
