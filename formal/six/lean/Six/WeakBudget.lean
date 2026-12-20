import Six.WeakFrame
import Six.LowBoth

/-!
# Transport after changing the two receiver observations

The weak-block payment uses the divergence of the full output, with
no loss of a factor in front of this term. The comparison with a new
pair of observations costs a separate squared distance.
-/

noncomputable section
namespace Six.WeakNoise

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameCov Frames Finset CostLow TerminalRows WeakTransport
open scoped Classical

variable (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

def variance := v.g * PhasePrice.C v.g v.s +
  2*v.g*(PhasePrice.P0 v.g v.s+k.θ)+b.D+5

theorem variance_eq (hg : 0 < v.g) :
    variance k v b = v.g + 3*v.s + 2*v.g*k.θ + b.D+5 := by
  unfold variance PhasePrice.C PhasePrice.P0
  rw [mul_add,mul_one,mul_div_cancel₀ _ hg.ne',mul_add, mul_assoc 2 v.g (v.s/v.g),
    mul_div_cancel₀ _ hg.ne']
  ring

theorem extra_le (hv : Valid v δ) : b.D+5 ≤ extra v (variance k v b) := by
  rw [extra,variance_eq k v b hv.hg]
  linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,Real.exp_one_gt_two,
    mul_nonneg hv.hg.le k.θ_nonneg]

theorem enough (hv : Valid v δ) : v.s + v.g ≤ variance k v b := by
  have he := extra_le k v b hv
  unfold extra at he
  linarith only [he,b.H_pos,b.D_ge]

theorem positive (hv : Valid v δ) : 0 < v.t + variance k v b := by
  have h := (FrameOutput.reference_pos v hv false true).trans_eq (hvalue v hv.hg)
  linarith only [h,enough k v b hv]

variable {n m p : ℕ} (x y : Word n)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {f : Frame} {i z : Row}
    {B Ω Ξ : Type} [MeasurableSpace B] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure B) [IsProbabilityMeasure ν]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

local notation "S" => weakSet x y k v d j
local notation "l" => Fintype.card S
local notation "V" => variance k v b
local notation "q" => (v.t+V)
local notation "t" => (b.d/2)

theorem transport (hv : Valid v δ)
    {L : Ω → Space l × Space m} {U : Ω → Space p}
    (J : Joined μ L U q (1+v.p) (allowance v k f i z))
    (G : Space (Fintype.card ↥(Sᶜ : Finset d.Index)) × B → Space m) (hG : Measurable G)
    {Z X : Ξ → Space l} {W T : Ξ → Space m} {M : ℝ}
    (hZ : Measurable Z) (hX : Measurable X) (hW : Measurable W) (hT : Measurable T)
    (hnew : μ.map L = observation ρ Z W t)
    (hold : ρ.map (fun ω => (X ω,T ω)) = read (received x y k v d j a) ν G (extra v V))
    (hzx : Integrable (fun ω => ‖Z ω-X ω‖^2) ρ)
    (hwt : Integrable (fun ω => ‖W ω-T ω‖^2) ρ)
    (herr : (∫ ω, ‖Z ω-X ω‖^2 ∂ρ) + (∫ ω, ‖W ω-T ω‖^2 ∂ρ) ≤ M*weakError v f i z)
    (hM : 2*(1+k.ε⁻¹)*(1+q/t)*M ≤ k.weak)
    (hj : 0 ≤ z.T)
    (hD : i.D = D x y k v d j a)
    (hcost : i.T = LowTransport.cost (J.law.map (projection L)))
    (hlow : i.EL = v.g * (∫ w, ‖U w.1.1 - w.1.2‖^2 ∂J.law)) :
    Transport k v f i z := by
  obtain ⟨γ,hγ,hp,hi,hc⟩ := start x y k v d j a ν G hG hv (enough k v b hv)
  rw [← hold] at hp
  rw [← hD] at hc
  have ht : 0 < t := half_pos (mul_pos (Real.exp_pos 1) b.η_pos)
  exact both J hZ hX hW hT hv.hg.le (positive k v b hv) ht hnew hp hi hc hzx hwt herr
    hM hj hcost hlow

end Six.WeakNoise
