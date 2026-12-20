import Six.HighWitness
import Six.HighMask

/-! The two axis scales undo the last amplitude exactly. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison Comparison.TwoRows
  FrameLabel DirectSim HighShared Real FrameClean CrossWeak
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {U : Table t y d w j} (F : U.PilotDraw) (b : Heats) {δ : ℝ}

theorem undo_scale (k : Constants) (hv : Valid v δ) (l : Bool) :
    √(interference k v l) / √(exp 1 * b.ell) *
      (if l then dE v b else dA k v b) = √v.g := by
  have ht := mul_pos (exp_pos (1 : ℝ)) b.ell_pos
  have hi := zero_lt_one.trans_le (references k v hv l).1
  have hh : 0 < (if l then dE v b else dA k v b) := by
    split
    · exact dE_pos v b hv
    · exact dA_pos k v b hv
  apply (sq_eq_sq₀ (mul_nonneg (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hh.le)
    (sqrt_nonneg _)).mp
  rw [mul_pow,div_pow,sq_sqrt hi.le,sq_sqrt ht.le,sq_sqrt hv.hg.le,
    div_mul_eq_mul_div,div_eq_iff ht.ne']
  cases l
  · change v.g * (PhasePrice.P0 v.g v.s + k.θ) * dA k v b ^ 2 = _
    linear_combination v.g * dA_identity k v b hv
  · change (v.z-v.g^2*v.r) * dE v b ^ 2 = _
    linear_combination dE_identity v b hv

local notation "m" => Fintype.card (parts d w (!j))
local notation "S" => FrameCleanRef.shared d w (!j)
local notation "e" => U.disclosure.experiment

theorem unscale_original (hv : Valid v δ) (ω : (e).Ω) (r : Fin m) :
    √(interference k v (decide (r ∈ S))) / √(exp 1 * b.ell) *
      (U.originalPair F.ξ (dA k v b) (dE v b) ω).2 r =
      √v.g * (U.originalPair F.ξ 1 1 ω).2 r := by
  let z := FrameLabel.project (FrameLabel.direct d w (!j)) (parts d w (!j))
    (U.pilotWord F.ξ ω)
  let y := restriction d w j (U.directMean ω)
  have he (a c : ℝ) : (U.originalPair F.ξ a c ω).2 r =
      scale d w j a 0 r * z r + c * inject d w (!j) y r := by
    change (FineRotation.diag (DirectSim.basis m) (scale d w j a 0) z +
      c • inject d w (!j) y) r = _
    rw [PiLp.add_apply,HighShared.diag_apply,PiLp.smul_apply,smul_eq_mul]
  rw [he,he,← undo_scale b k hv (decide (r ∈ S)),mul_assoc]
  by_cases hr : r ∈ S
  · simp only [DirectSim.scale,ite_eq_left hr,decide_eq_true hr,ite_true,zero_mul,zero_add,one_mul]
  · simp only [DirectSim.scale,ite_eq_right hr,decide_eq_false hr,Bool.false_eq_true,ite_false,
      outside d w (!j) y hr,mul_zero,add_zero,one_mul]

end Six.EntranceReal.RealFlow
