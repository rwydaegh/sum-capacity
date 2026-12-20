import Six.OutputErrorBlock
import Six.OutputErrorPilot

/-! # Estimating the interference in the rotated coordinates

The candidate estimate applies the same two frame operators as the
actual word. Hence the part estimated from the high reading costs
only the sum of squared sines. The conditional expectation minimizes
the error over the observable subspace.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison Frames Letters.Channel
open scoped RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Reference} {i j : Row} {f : Frame}
local notation "I" => active a w r
local notation "V" => Block I E

/-- On these axes the direct B coordinate lies along hi, the direct
A coordinate along lo. The latter is unused on an unpaired line. -/
def interference (A B : V) := scale (cosine a w r) B - scale (sine a w r) A

theorem interference_axis (l : I) (z : Space n) :
    ⟪lo l.val.val (!r), z⟫ =
      cosine a w r l * ⟪hi l.val.val r, z⟫ -
      sine a w r l * ⟪lo l.val.val r, z⟫ := by
  rw [direct_hi,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  rfl

theorem trial_difference (A B H μ U : V) :
    interference a w r A B - interference a w r H U =
      scale (sine a w r) (H-A) + (scale (cosine a w r) (B-μ) +
        scale (cosine a w r) (μ-U)) := by
  ext l
  simp only [interference,PiLp.sub_apply,PiLp.add_apply,scale_apply,smul_sub]
  abel

theorem predict (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {ξ ρ K : ℝ} (hg : 0 < v.g) (hξ : 0 < ξ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hB : f.B = B a w) (A B H μ U : V)
    (hH : ∀ l, ‖(H-A) l‖^2 = 1+d v.g)
    (hR : ‖B-μ‖^2 ≤ i.eB)
    (hU : ‖μ-U‖^2 ≤ meanRate ξ ρ K * (1+d v.g) * M v i j)
    (hW : interference a w r H U ∈ W) :
    ‖interference a w r A B - W.starProjection (interference a w r A B)‖^2 ≤
      pilotRate ξ ρ K * (1+d v.g) * (M v i j + f.B) := by
  have hc (Z : V) : ‖scale (cosine a w r) Z‖^2 ≤ ‖Z‖^2 := by
    have hu := scale_norm zero_le_one (fun l => (axis_bounds a w r l).2) Z
    rw [one_mul] at hu
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  have htrial : ‖interference a w r A B - W.starProjection (interference a w r A B)‖ ≤
      ‖interference a w r A B - interference a w r H U‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (f := fun z : W => ‖interference a w r A B - z.val‖)
      ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ (⟨_,hW⟩ : W)
  rw [trial_difference a w r A B H μ U] at htrial
  exact prediction hg hξ hρ hK (by rw [noise_energy a w r hH,hB])
    ((hc _).trans hR) ((hc _).trans hU) (pow_le_pow_left₀ (norm_nonneg _) htrial 2)

end Six.OutputError
