import Six.MeanWindowLowMoment
import Six.MeanWindowHighAxes
import Six.MeanCovGeometry
import Six.DirectSimMean
import Six.FramePower

/-! The two signal terms must be tested together. Their ambient
directions are orthogonal and are fixed by the same low projection. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open FrameLabel FrameCov MeanCov MeanWindowHigh DirectSim TerminalRows
  PilotCharge Comparison
open scoped Classical

section
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ (Space n)) (S : Finset ι)
    (f : OrthonormalBasis κ ℝ (Space n)) (T : Finset κ)

theorem extend_fix (P : Space n →ₗ[ℝ] Space n) (hp : ∀ i ∈ S, P (e i) = e i)
    (u : Space (Fintype.card S)) : P (extend e S u) = extend e S u := by
  rw [MeanWindowHigh.extend,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,hp _ ((Fintype.equivFin S).symm i).property]

theorem extend_ortho (h : ∀ i ∈ S, ∀ r ∈ T, ⟪e i,f r⟫ = 0)
    (u : Space (Fintype.card S)) (v : Space (Fintype.card T)) :
    ⟪extend e S u,extend f T v⟫ = 0 := by
  unfold MeanWindowHigh.extend
  rw [sum_inner]
  refine sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,
    h _ ((Fintype.equivFin S).symm i).property _ ((Fintype.equivFin T).symm j).property,
    mul_zero,mul_zero]
end

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {δ : ℝ}

local notation "S" => weak d w j
local notation "L" => lowSet x d w j v
local notation "e" => FrameLabel.direct d w (!j)
local notation "f" => terminalAxes x (design d w j x v)
local notation "l" => Fintype.card S
local notation "p" => Fintype.card L

theorem signal (hb : Bounds x v.g (lowProj d w j)) (u : Space l) (y : Space p) :
    Moment x.p.dist v.g
      (fun i => ⟪u,weakSignal d w j (x.X i)⟫ + ⟪y,lowSignal d w j x v (x.X i)⟫)
      (3/4 * (‖u‖^2 + ‖y‖^2)) := by
  let z := extend e S u + extend f L y
  have he (i : x.I) : ⟪u,weakSignal d w j (x.X i)⟫ + ⟪y,lowSignal d w j x v (x.X i)⟫ =
      ⟪z,x.X i⟫ := by
    unfold z weakSignal lowSignal
    rw [inner_add_left,extend_inner,extend_inner]
  have hl : lowProj d w j z = z := by
    unfold z
    rw [map_add,extend_fix e S _ (weak_low d w j),extend_fix f L _ (pilot_low x d w j v)]
  have hn : ‖z‖^2 = ‖u‖^2 + ‖y‖^2 := by
    unfold z
    rw [norm_add_sq_real,extend_ortho e S f L (weak_outside d w j x v),
      extend_norm,extend_norm]
    ring
  have hh := hb.low z hl
  rw [sigma_inner,hn] at hh
  simp_rw [he]
  refine ⟨((word_center x).1.const_inner (𝕜 := ℝ) z).integrable_sq,?_⟩
  rw [← axisPower_integral]
  exact hh

end Six.MeanWindowLow
