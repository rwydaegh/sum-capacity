import Six.HotComparison

/-!
# Low-coordinate coupling after the upper heat comparison

The two physical side readings at heats one and D determine the
entropy drop. Only the change of side information at heat one and
the upper bound on the final Gaussian reading enter here.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow FrameClean
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}
    (k : Constants) (b : Heats) (f : Frame) (i z : Row) (u : ℝ)

local notation "r" => charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u
local notation "E" => residual v i z

variable {m : ℕ} {B C : Type}
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- A coupling budget for any experiment meeting the comparison at
the lower heat. The minimizing plan for the weak block is retained. -/
def Budget (S : Measure (B × Space m)) : Prop :=
  ∀ {l : ℕ} {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [TopologicalSpace W] [PolishSpace W] [BorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Space l × W} {U : Ω → Space m},
    Measurable X → Measurable U → Integrable (fun ω => ‖(X ω).1‖^2) μ →
    ∀ V K : ℝ, 0 ≤ K → K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low →
    μ.map U = S.snd → info (μ.map (fun ω => (X ω,U ω))) ≤ info S +
      ENNReal.ofReal (K*v.g*(E+k.θ*f.B)/2) →
    Nonempty (CostLow.Joined μ X U V (1+v.p) (allowance v k f i z))

theorem budget_of_hot {S T : Measure (B × Space m)} [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] {υ : Measure (C × Space m)} [IsProbabilityMeasure υ]
    (hf : Fits x a w j v b S T)
    (hv : Valid v δ) (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hR : i.R = r) (hd : 0 ≤ i.D₁) (hd' : i.D₁ ≤ k.res*E)
    (hhot : T.snd = υ.snd ∧ info T ≤ info υ + ENNReal.ofReal ((1+v.g*v.r)*i.D₁/2))
    (hT : divergence υ (v.p+b.D) ≤ ENNReal.ofReal (i.TD/2)) :
    Budget v k b f i z u S := by
  intro l Ω W _ _ _ _ _ _ μ _ X U hX hU hi V K hK hfit h₁ hchange
  exact measured_join x a w j v k b f i z u hf hv hτ hτ' hX hU hi V hK hR hfit hd hd'
    h₁ hhot.1 hchange hhot.2 hT

local notation "F" => design a w j x v
variable {t : Scales k v}
    (T : Table t x a w j) (h : PilotCharge.Record x k (design a w j x v) T.s v i z)

instance upperLaw_prob (D : ℝ) : IsProbabilityMeasure (upperLaw x a w j v T i z h D) := by
  unfold upperLaw
  infer_instance

theorem budget (hv : Valid v δ) (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hR : i.R = r) (hd : i.D₁ = T.dev 1) (hd' : i.D₁ ≤ k.res*E)
    (hT : divergence (upperLaw x a w j v T i z h b.D) (v.p+b.D) ≤ ENNReal.ofReal (i.TD/2)) :
    Budget v k b f i z u (observedLow x a w j v (b.D+4) 1) := by
  have hD : 1 ≤ b.D := by linarith only [b.H_pos,b.D_ge]
  have hnn : 0 ≤ i.D₁ := by
    rw [hd,Table.dev,← loss_real x k F T.s h 0 one_pos]
    exact ENNReal.toReal_nonneg
  exact @budget_of_hot n x P R a w j v δ k b f i z u _ _ _ _ _ _ _ _ _
    (observedLow x a w j v (b.D+4) 1) (observedLow x a w j v (b.D+4) b.D)
    (observedLow_probability x a w j v _ _) (observedLow_probability x a w j v _ _)
    (upperLaw x a w j v T i z h b.D) (upperLaw_prob x a w j v k i z T h b.D)
    (measured_fit x a w j v b hv)
    hv hτ hτ' hR hnn hd' (hot_change x a w j v T i z h b.D hD hd) hT

end Six.TerminalRows
