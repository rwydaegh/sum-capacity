import Six.HighArms

/-! # The input law and the price of changing the high reading -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "q" => Design.dimV F
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}
    {ρ : Measure T.Paired} [IsProbabilityMeasure ρ]

local notation "a" => dA k v b
local notation "c" => dE v b
local notation "s" => (b.d/2)
local notation "N" => topup d w j x v k b c s h.r
local notation "μ" => ρ.prod N
local notation "Z" => T.trialWeak
local notation "X" => T.trialInput ξ b
local notation "Y" => T.trialNew ξ b
local notation "U" => T.trialLow ξ

theorem trial_target (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : MeasurePreserving Prod.fst ρ (T.withReadings h)) :
    (μ).map (fun z => ((Z z,X z),U z)) = target d w j x v k b a c s := by
  have he := T.input_target h b hv (dA_pos k v b hv).le (dE_pos v b hv).le
    (HighShared.half_pos b).le (T.warm_margin h b hv hg) hz hp
  refine Eq.trans ?_ he
  refine congrArg (Measure.map · (μ)) ?_
  funext u
  rw [trialInput,T.base_restore,trialLow,fullPilot,map_add (lowSignal d w j x v)]
  rfl

omit [IsProbabilityMeasure ρ] in
theorem trial_cost (f : Frame) (hv : Valid v δ)
    (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable (fun u => ‖T.shifted u.1.1.1-u.2‖^2) ρ)
    (he : (∫ u, ‖T.shifted u.1.1.1-u.2‖^2 ∂ρ) ≤
      (v.g*v.r+h.r)*(h.W*Comparison.residual v i z+(k.θ⁻¹+2)*i.eB+2*k.θ*f.B)) :
    Integrable (fun u => ‖Y u - X u‖^2) μ ∧ (∫ u, ‖Y u - X u‖^2 ∂μ) ≤
      s*HighShared.price k b h.W*v.g*(Comparison.residual v i z+k.θ*f.B) := by
  have hp : MeasurePreserving Prod.fst μ ρ := ⟨measurable_fst,Measure.fst_prod⟩
  have hd (u : T.TrialPoint) : ‖Y u - X u‖^2 ≤
      (c)^2*‖T.shifted u.1.1.1.1 - u.1.2‖^2 :=
    warm_distance d w j c _ _ (T.baseHigh ξ a c u.1.1) u.2.1.2
  obtain ⟨h₁,h₂⟩ := scaled_cost hp hx hy hi hd he
  exact ⟨h₁,h₂.trans (HighShared.price_bound k v f i z b h.W hv h.W_large h.r_pos
    h.r_small h.private_nonnegative h.small)⟩

end Six.FrameClean.Table
