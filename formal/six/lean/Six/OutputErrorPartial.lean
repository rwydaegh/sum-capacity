import Six.OutputErrorCandidate

/-! # Prediction with unmatched active coordinates

Only an upper bound on the coordinate noise energies is needed.
An unmatched coordinate receives zero noise and zero sine weight.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  Frames Comparison FineRotation
open scoped ENNReal RealInnerProductSpace

variable {E Ω L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace L]
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (a : Planes.Decomposition P Q) (w : ℝ) (r : Bool)
    (e : OrthonormalBasis (active a w r) ℝ E)
    {μ : Measure Ω} {U V : L → E} {C : Ω → L} {A B m : Ω → E}
    {v : Reference} {i j : Row} {f : Frame}

local notation "c₀" => cosine a w r
local notation "s₀" => sine a w r

theorem noise_bound {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {N : Block (active a w r) D} {t : ℝ} (hN : ∀ i, ‖N i‖^2 ≤ t) :
    ‖scale (sine a w r) N‖^2 ≤ t * Frames.B a w := by
  rw [scale_energy,← sine_sum a w r,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left (hN i) (sq_nonneg _)

theorem candidate_le [FiniteDimensional ℝ E] {ξ ρ K : ℝ} (hg : 0 < v.g) (hξ : 0 < ξ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hf : f.B = Frames.B a w) (hc : Measurable C)
    (ha : Measurable A) (hb : Measurable B) (hu : Measurable U) (hv : Measurable V)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hm : MemLp m 2 μ)
    (hU : MemLp (U ∘ C) 2 μ) (hV : MemLp (V ∘ C) 2 μ)
    (hH : ∀ l, ‖(coord e hU-coord e hA) l‖^2 ≤ 1+d v.g)
    (hR : (∫ z, ‖B z-m z‖^2 ∂μ) ≤ i.eB)
    (hM : (∫ z, ‖m z-V (C z)‖^2 ∂μ) ≤ meanRate ξ ρ K * (1+d v.g) * M v i j)
    {O Z : Ω → E} (hO : ∀ z, O z = rotateWord a w r e (A z) (B z) + Z z) :
    let G := candidateMap a w r e U V
    let R := candidateResidual a w r e A B U V C
    Measurable G ∧ Measurable R ∧ MemLp R 2 μ ∧ MemLp (G ∘ C) 2 μ ∧
      (∀ z, O z = R z + Z z + G (C z)) ∧
      (∫ z, ‖R z‖^2 ∂μ) ≤ pilotRate ξ ρ K * (1+d v.g) * (M v i j + f.B) := by
  have hp : Measurable (candidateMap a w r e U V) :=
    ((diag e c₀).measurable.comp hv).sub ((diag e s₀).measurable.comp hu)
  have ho : Measurable (fun z => rotateWord a w r e (A z) (B z)) :=
    ((diag e c₀).measurable.comp hb).sub ((diag e s₀).measurable.comp ha)
  have hx := rotated_lp a w r e hA hB
  have hy := rotated_lp a w r e hU hV
  refine ⟨hp,ho.sub (hp.comp hc),hx.sub hy,hy,?_,?_⟩
  · intro z
    rw [hO]
    unfold candidateResidual
    abel
  have h₁ : ‖coord e hB-coord e hm‖^2 ≤ i.eB := by
    rw [← coord_sub e hB hm,coord_energy]
    exact hR
  have h₂ : ‖coord e hm-coord e hV‖^2 ≤ meanRate ξ ρ K * (1+d v.g) * M v i j := by
    rw [← coord_sub e hm hV,coord_energy]
    exact hM
  have hh (T : Block (active a w r) (Lp ℝ 2 μ)) : ‖scale c₀ T‖^2 ≤ ‖T‖^2 := by
    have hu' := scale_norm zero_le_one (fun l => (axis_bounds a w r l).2) T
    rw [one_mul] at hu'
    exact pow_le_pow_left₀ (norm_nonneg _) hu' 2
  have he : ‖coord e (hx.sub hy)‖^2 ≤
      pilotRate ξ ρ K * (1+d v.g) * (M v i j + f.B) := by
    rw [coord_sub e hx hy,rotated_coord a w r e hA hB,rotated_coord a w r e hU hV,
      trial_difference a w r _ _ _ (coord e hm)]
    exact prediction hg hξ hρ hK (by rw [hf]; exact noise_bound a w r hH)
      ((hh _).trans h₁) ((hh _).trans h₂) le_rfl
  rw [coord_energy] at he
  exact he

end Six.OutputError

