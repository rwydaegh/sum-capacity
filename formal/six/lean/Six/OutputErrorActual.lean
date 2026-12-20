import Six.OutputErrorGenerated
import Six.OutputErrorEndpoint
import Six.OutputErrorOrient

/-! # The amplitude cost in the receiver's entropy convention

The two endpoint laws are allowed to live on the original receiver
space. Each law includes the retained side information. The two
Gaussian pilot noises are introduced only in the comparison proof.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real Set
  Comparison Frames PhasePrice FineRotation OutputSecond
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω Ξ B β A₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ξ] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace β] [MeasurableSpace A₀]
    {n m : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d₀ : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    (e : OrthonormalBasis (active d₀ w r) ℝ (Space m))
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Y : Ω → Space m) (W : Ω → β) (O R : β → Space m) (L : β → B) (N : B → Space m)
    {τ δ K₀ : ℝ} {v : Reference} {i j : Row} {f : Frame}

local notation "E" => Space m
local notation "c₀" => cosine d₀ w r
local notation "s₀" => sine d₀ w r
local notation "q" => (1/C v.g v.s)
local notation "p" => (1/d v.g)
local notation "dd" => d v.g
local notation "γ" => stdGaussian E
local notation "M₀" => Measure.prod (ρ.prod γ) γ

set_option maxHeartbeats 1200000 in
theorem actual_amplitude {U V : Ξ → E} {Z : Ξ → A₀} (b : A₀ ≃ᵐ B × E)
    (hv : Valid v δ) (ht : 0 < τ) (hk : 0 ≤ K₀)
    (hy : Measurable Y) (hw : Measurable W) (ho : Measurable O) (hr : Measurable R)
    (hl : Measurable L) (hn : Measurable N)
    (hY : MemLp Y 2 ρ) (hO : MemLp (O ∘ W) 2 ρ) (hR : MemLp (R ∘ W) 2 ρ)
    (hN : MemLp (N ∘ L ∘ W) 2 ρ)
    (hscore : measuredScore ρ Y W τ q ≤ K₀*M v j i)
    (hdiff : (∫ z, ‖N (L (W z))-O (W z)‖^2 ∂ρ) ≤ (3*(√f.B+√j.eB))^2)
    (henergy : (∫ z, ‖R (W z)‖^2 ∂ρ) = i.eB/v.g)
    (hi : IndepFun (fun z => (Y z,O (W z),N (L (W z)))) (R ∘ W) ρ)
    (hzero : (∫ z, R (W z) ∂ρ) = 0)
    (hz : Measurable Z) (hu : Measurable U) (hv' : Measurable V)
    (hi₀ : MemLp U 2 μ) (hi₁ : MemLp V 2 μ)
    (h₀' : μ.map (fun z => (U z,b (Z z))) =
      (M₀).map (fun z => (physical e c₀ τ Y (O ∘ W) (R ∘ W) 0 z,side τ dd Y (L ∘ W) z)))
    (h₁' : μ.map (fun z => (V z,b (Z z))) =
      (M₀).map (fun z => (physical e c₀ τ Y (O ∘ W) (R ∘ W) 1 z,side τ dd Y (L ∘ W) z))) :
    conditionalKL μ U Z 1 ≠ ∞ ∧ conditionalKL μ V Z 1 ≠ ∞ ∧
    v.a * (conditionalH μ V Z 1 - conditionalH μ U Z 1) ≤
      amplitude v f i j (6*((√K₀+3)+2)) (bSq d₀ w) (weight v (bSq d₀ w)) := by
  have hI := independent e c₀ ρ τ dd q p hy (ho.comp hw) (hn.comp (hl.comp hw)) (hr.comp hw) hi
  have hh := generated d₀ w r e ρ Y W O R L N hv ht hk hy hw ho hr hl hn
    hY hO hR hN hscore hdiff henergy hI hzero
  obtain ⟨h₅,h₆,h₇⟩ := contrast e c₀ ρ μ b (cosine_pos d₀ w r) ht (d_pos hv.hg)
    hy (ho.comp hw) (hr.comp hw) (hl.comp hw) hY hO hR hz hu hv' hi₀ hi₁ h₀' h₁'
  refine ⟨h₅,h₆,?_⟩
  rw [h₇]
  exact hh

end Six.OutputError.Reading
