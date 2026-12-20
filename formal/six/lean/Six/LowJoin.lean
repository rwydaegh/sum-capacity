import Six.LowHeating
import Six.CostLow

/-!
# Low-coordinate coupling at the measured pilot loss

The two comparisons of side information use the observations at
variances one and D. The intermediate entropy drop is paid for by
the pilot loss. The minimizing Gaussian in the other block is drawn
only after this coupling.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) {P R : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference) {δ : ℝ}

variable {m l : ℕ} {Ω W B C : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace B] [MeasurableSpace C] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace C] [Nonempty C] [TopologicalSpace W] [PolishSpace W]
    [BorelSpace W] [Nonempty W] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Space l × W} {U : Ω → Space m}
    {σ τ : Measure (B × Space m)} {υ : Measure (C × Space m)}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] [IsProbabilityMeasure υ]

variable (k : Constants) (b : Heats) (f : Frame) (i z : Row) (u : ℝ)

local notation "r" => charge (x := x) (d := a) (w := w) (j := j) (v := v) (k := k) u
local notation "E" => residual v i z
local notation "H" => b.D + 4

def allowance := i.TD + k.low*(i.R + residual v i z + v.g*k.θ*f.B)

theorem low_join (hv : Valid v δ) (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hX : Measurable X) (hU : Measurable U) (hi : Integrable (fun ω => ‖(X ω).1‖^2) μ)
    (V : ℝ) {K : ℝ} (hK : 0 ≤ K) (hR : i.R = r)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hd : 0 ≤ i.D₁) (hd' : i.D₁ ≤ k.res*E)
    (h₁ : μ.map U = σ.snd) (h₂ : τ.snd = υ.snd)
    (hchange : info (μ.map (fun ω => (X ω,U ω))) ≤ info σ +
      ENNReal.ofReal (K*v.g*(E+k.θ*f.B)/2))
    (hhot : info τ ≤ info υ + ENNReal.ofReal ((1+v.g*v.r)*i.D₁/2))
    (hT : divergence υ (v.p+b.D) ≤ ENNReal.ofReal (i.TD/2))
    (hσ : divergence σ (1+v.p) = ENNReal.ofReal (lossGiven x a w j v (H) 1/2))
    (hτD : divergence τ (v.p+b.D) = ENNReal.ofReal (lossGiven x a w j v (H) b.D/2)) :
    Nonempty (CostLow.Joined μ X U V (1+v.p) (allowance v k f i z)) := by
  have hD : 1 ≤ b.D := by linarith only [b.H_pos,b.D_ge]
  have hB : 1 ≤ b.D+4 := by linarith
  have he := conditional_drop x a w j v k u hv hτ hτ' hB hD
  rw [← hR] at he
  have hu : divergence σ (1+v.p) ≤ divergence τ (v.p+b.D) +
      ENNReal.ofReal ((b.D-1)/(1-(k.θ+u))*i.R/2) := by
    rw [hσ,hτD]
    refine le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he zero_le_two)) ?_
    rw [add_div]
    exact ENNReal.ofReal_add_le
  have hx : 0 ≤ v.g*v.r := mul_nonneg hv.hg.le (by linarith only [hv.near.r_lo])
  have hQ := residual_nonneg v i z hv.hg
  have hc := add_pos one_pos hv.hp
  obtain ⟨J⟩ := CostLow.low hX hU hi V hc h₁ h₂ hchange hhot hu hT hD hτ'
    i.hR hv.hg.le (by linarith only [hv.hg']) k.θ_nonneg f.hB hQ hx hd hd' hK
    k.res_nonneg i.hTD
  have hpos : 0 ≤ i.R + E + v.g*k.θ*f.B := add_nonneg (add_nonneg i.hR hQ)
    (mul_nonneg (mul_nonneg hv.hg.le k.θ_nonneg) f.hB)
  exact ⟨{ J with low_cost := J.low_cost.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hfit hpos) _) hc.le) }⟩

end Six.TerminalRows
