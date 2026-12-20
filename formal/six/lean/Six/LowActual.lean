import Six.LowJoin
import Six.LowConditional

/-!
# The two measured laws in the low-coordinate coupling

First keep the complement at heat D + 4. In the common low coordinates
use either one or D. Both laws use the original finite word and its
direct axes. The two information changes still have to be bounded.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}

local notation "F" => design a w j x v
local notation "ref" => powerAt x a w j v (FramePilotRef.power a w j v)
local notation "axes" => terminalAxes x F
local notation "refQ" => terminalQ x F ref
local notation "A" => lowSet x a w j v

theorem on_low : ∀ i ∈ A, (refQ) i = v.p := by
  rintro (i|i) hi
  · have hh : tag a w ((Fintype.equivFin ↥((parts a w j)ᶜ : Finset a.Index)).symm i).val =
        (false,false) := (mem_filter.mp hi).2
    change FramePilotRef.power a w j v _ = v.p
    unfold FramePilotRef.power
    rw [hh, ite_eq_right]
    cases j <;> decide
  · exact False.elim (mem_filter.mp hi).2

def observedLow (B h : ℝ) :
    Measure (Space (Fintype.card ↥((A)ᶜ : Finset _)) × Space (Fintype.card A)) :=
  LowConditional.joint axes x.p x.X A (reading x a w j v B h)

instance observedLow_probability (B h : ℝ) :
    IsProbabilityMeasure (observedLow x a w j v B h) := by
  unfold observedLow
  infer_instance

theorem observedLow_divergence (hv : Valid v δ) {B h : ℝ} (hB : 0 < B) (hh : 0 < h) :
    divergence (observedLow x a w j v B h) (v.p+h) =
      ENNReal.ofReal (lossGiven x a w j v B h/2) := by
  let S := reading x a w j v B h
  have hs : ∀ i, 0 < S i := by
    intro i
    unfold S reading
    split <;> assumption
  have hq : ∀ i, 0 ≤ (refQ) i :=
    ref_nonneg x F ref (fun _ => power_nonneg a w j v hv _)
  refine LowConditional.divergence_eq axes x.p x.X refQ A S hs
    (fun i => add_pos_of_nonneg_of_pos (hq i) (hs i)) ?_
  intro i hi
  rw [on_low x a w j v i hi]
  simp only [S,reading,ite_eq_left hi]

theorem observedLow_formula (B h : ℝ) :
    observedLow x a w j v B h =
      (x.p.dist.prod ((GaussianInputs.normal (Fintype.card (↥((A)ᶜ : Finset _))) B).prod
        (GaussianInputs.normal (Fintype.card A) h))).map
          (fun z => (FrameLabel.project axes (A)ᶜ (x.X z.1) + z.2.1,
            FrameLabel.project axes A (x.X z.1) + z.2.2)) := by
  refine LowConditional.two_heats axes x.p x.X A _ ?_ ?_
  · intro l hl
    exact ite_eq_right (mem_compl.mp hl)
  · intro l hl
    exact ite_eq_left hl

def lowLaw (h : ℝ) :=
  (x.p.dist.prod (GaussianInputs.normal (Fintype.card A) h)).map
    (fun z => FrameLabel.project axes A (x.X z.1) + z.2)

theorem low_marginal (B h : ℝ) :
    (observedLow x a w j v B h).snd = lowLaw x a w j v h := by
  let ρ := GaussianInputs.normal (Fintype.card (↥((A)ᶜ : Finset _))) B
  let ν := GaussianInputs.normal (Fintype.card A) h
  have he := Measure.map_prod_map x.p.dist (ρ.prod ν) measurable_id measurable_snd
  rw [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] at he
  have hm : Measurable (fun z : x.I × _ => FrameLabel.project axes A (x.X z.1) +
      (z.2 : Space (Fintype.card A))) :=
    ((measurable_of_finite (fun i => FrameLabel.project axes A (x.X i))).comp measurable_fst).add
      measurable_snd
  have hg : Measurable (fun z : x.I × Space (Fintype.card (↥((A)ᶜ : Finset _))) ×
      Space (Fintype.card A) => (FrameLabel.project axes (A)ᶜ (x.X z.1) + z.2.1,
        FrameLabel.project axes A (x.X z.1) + z.2.2)) :=
    (((measurable_of_finite (fun i => FrameLabel.project axes (A)ᶜ (x.X i))).comp
      measurable_fst).add measurable_snd.fst).prodMk
      (((measurable_of_finite (fun i => FrameLabel.project axes A (x.X i))).comp
        measurable_fst).add measurable_snd.snd)
  rw [observedLow_formula, Measure.snd, Measure.map_map measurable_snd hg, lowLaw]
  change _ = (x.p.dist.prod ν).map _
  rw [he, Measure.map_map hm (measurable_id.prodMap measurable_snd)]
  rfl

variable (k : Constants) (b : Heats) (f : Frame) (i z : Row) (u : ℝ)

local notation "r" => charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u
local notation "E" => residual v i z
local notation "σ" => observedLow x a w j v (b.D+4) 1
local notation "τ" => observedLow x a w j v (b.D+4) b.D

/-- The measured laws supply the two numerical inputs to low_join. -/
theorem measured_costs (hv : Valid v δ) :
    divergence σ (1+v.p) = ENNReal.ofReal (lossGiven x a w j v (b.D+4) 1/2) ∧
    divergence τ (v.p+b.D) = ENNReal.ofReal (lossGiven x a w j v (b.D+4) b.D/2) := by
  have hD : 0 < b.D := by linarith only [b.H_pos,b.D_ge]
  have hB : 0 < b.D+4 := by positivity
  refine ⟨?_,observedLow_divergence x a w j v hv hB hD⟩
  rw [add_comm 1]
  exact observedLow_divergence x a w j v hv hB one_pos

section Joined

variable {l m : ℕ} {Ω W C B : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] [TopologicalSpace W]
    [PolishSpace W] [BorelSpace W] [Nonempty W] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Space l × W} {U : Ω → Space m}
    {υ : Measure (C × Space m)} [IsProbabilityMeasure υ]

def Fits (S T : Measure (B × Space m)) : Prop :=
  divergence S (1+v.p) = ENNReal.ofReal (lossGiven x a w j v (b.D+4) 1/2) ∧
    divergence T (v.p+b.D) = ENNReal.ofReal (lossGiven x a w j v (b.D+4) b.D/2)

theorem measured_join {S T : Measure (B × Space m)} [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] (hf : Fits x a w j v b S T)
    (hv : Valid v δ) (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hX : Measurable X) (hU : Measurable U) (hi : Integrable (fun ω => ‖(X ω).1‖^2) μ)
    (V : ℝ) {K : ℝ} (hK : 0 ≤ K) (hR : i.R = r)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hd : 0 ≤ i.D₁) (hd' : i.D₁ ≤ k.res*E)
    (h₁ : μ.map U = S.snd) (h₂ : T.snd = υ.snd)
    (hchange : info (μ.map (fun ω => (X ω,U ω))) ≤ info S +
      ENNReal.ofReal (K*v.g*(E+k.θ*f.B)/2))
    (hhot : info T ≤ info υ + ENNReal.ofReal ((1+v.g*v.r)*i.D₁/2))
    (hT : divergence υ (v.p+b.D) ≤ ENNReal.ofReal (i.TD/2)) :
    Nonempty (CostLow.Joined μ X U V (1+v.p) (allowance v k f i z)) := by
  exact low_join x a w j v k b f i z u hv hτ hτ' hX hU hi V hK hR hfit hd hd'
    h₁ h₂ hchange hhot hT hf.1 hf.2

end Joined

theorem measured_fit (hv : Valid v δ) :
    Fits x a w j v b σ τ := measured_costs x a w j v b hv

end Six.TerminalRows
