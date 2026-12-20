import Six.OutputErrorCoordinates

/-! # The innovation after a second high-coordinate reading

Starting from a pilot with variance τ and an extra observation with
variance d, rotate their standard noises into the observed innovation
and the remaining independent one. The second identity gives the
score correction in the original coordinates.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real FineRotation
open scoped ENNReal RealInnerProductSpace

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis ι ℝ E)
    {τ d : ℝ}

def postDev (τ d : ℝ) := √τ * √d / √(τ+d)

def noises (τ d : ℝ) (z : E × E) :=
  ((√τ/√(τ+d)) • z.1 + (√d/√(τ+d)) • z.2,
    (√d/√(τ+d)) • z.1 - (√τ/√(τ+d)) • z.2)

theorem postDev_pos (ht : 0 < τ) (hd : 0 < d) : 0 < postDev τ d := by
  unfold postDev
  positivity

theorem postDev_sq (ht : 0 < τ) (hd : 0 < d) :
    postDev τ d ^ 2 = (τ⁻¹ + d⁻¹)⁻¹ := by
  rw [postDev,div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt hd.le,sq_sqrt (by positivity)]
  have := add_pos ht hd
  field_simp
  ring

local notation "γ" => stdGaussian E

include e in
theorem noises_law (ht : 0 < τ) (hd : 0 < d) :
    MeasurePreserving (noises (E := E) τ d) ((γ).prod γ) ((γ).prod γ) := by
  have he : (√τ/√(τ+d))^2 + (√d/√(τ+d))^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt ht.le,sq_sqrt hd.le,sq_sqrt (by positivity),
      ← add_div,div_self (by positivity)]
  have hh := rotate_law e (a := fun _ => √τ/√(τ+d)) (b := fun _ => √d/√(τ+d)) (fun _ => he)
  have heq : rotate e (fun _ => √τ/√(τ+d)) (fun _ => √d/√(τ+d)) = noises τ d := by
    funext z
    simp only [rotate,mix,diag_const,noises]
  rw [heq] at hh
  exact ⟨by unfold noises; fun_prop,hh.map_eq⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem after_extra (ht : 0 < τ) (hd : 0 < d) (K : E) (z : E × E) :
    let U := K + √τ • z.1
    let H := U + √d • z.2
    let N := noises τ d z
    H = K + √(τ+d) • N.1 ∧
    U = K + (τ/√(τ+d)) • N.1 + postDev τ d • N.2 ∧
    (postDev τ d)⁻¹ • N.2 = (√τ)⁻¹ • z.1 + (1/d) • (U-H) := by
  have hτ := sqrt_pos.mpr ht
  have hd' := sqrt_pos.mpr hd
  have hp := sqrt_pos.mpr (add_pos ht hd)
  have ha : √(τ+d) * (√τ/√(τ+d)) = √τ := by field_simp
  have hb : √(τ+d) * (√d/√(τ+d)) = √d := by field_simp
  have hc : τ/√(τ+d) * (√τ/√(τ+d)) + postDev τ d * (√d/√(τ+d)) = √τ := by
    unfold postDev
    field_simp
    rw [sq_sqrt hd.le,sq_sqrt (add_pos ht hd).le]
  have he : τ/√(τ+d) * (√d/√(τ+d)) = postDev τ d * (√τ/√(τ+d)) := by
    unfold postDev
    field_simp
    rw [sq_sqrt ht.le]
  have hf : (postDev τ d)⁻¹ * (√d/√(τ+d)) = (√τ)⁻¹ := by
    unfold postDev
    field_simp
  have hg : (postDev τ d)⁻¹ * (√τ/√(τ+d)) = 1/d*√d := by
    unfold postDev
    field_simp
    rw [sq_sqrt hd.le]
  simp only [noises,smul_add,smul_sub,smul_smul,ha,hb,hf,hg]
  refine ⟨by abel,?_,by abel⟩
  have hh := congrArg (fun r : ℝ => r • z.1) hc
  change (_+_) • z.1 = √τ • z.1 at hh
  rw [add_smul] at hh
  rw [he,← hh]
  abel

end Six.OutputError
