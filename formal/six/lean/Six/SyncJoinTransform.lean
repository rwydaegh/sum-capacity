import Six.SyncJoinRotate
import Six.SyncJoinClocks

/-! Rotating only the high block preserves the standard Gaussian
and commutes with the full standardization and posterior regression.
Only the high heats must be equal. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Real SyncGradient FineDiagonal FineRotation Finset
open scoped RealInnerProductSpace

variable {n m : ℕ} (O : Space m ≃ₗᵢ[ℝ] Space m)

local notation "L" => liftHigh n O

theorem lift_low (z : Space (n+m)) : fstMap n m (L z) = fstMap n m z :=
  fst_stack _ _

theorem lift_high (z : Space (n+m)) : sndMap n m (L z) = O (sndMap n m z) :=
  stack_snd _ _

theorem decompose (z : Space (n+m)) :
    stack (fstMap n m z) (sndMap n m z) = z :=
  (unstack n m).symm_apply_apply _

theorem lift_norm (z : Space (n+m)) : ‖L z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖stack (fstMap n m z) (O (sndMap n m z))‖^2 = _
  rw [stack_sq,O.norm_map,← stack_sq,decompose]

theorem lift_std (n : ℕ) :
    MeasurePreserving (liftHigh n O) (stdGaussian (Space (n+m))) (stdGaussian (Space (n+m))) := by
  have hp : MeasurePreserving O (stdGaussian (Space m)) (stdGaussian (Space m)) :=
    ⟨O.continuous.measurable,stdGaussian_map O⟩
  have hu := (MeasurePreserving.id (stdGaussian (Space n))).prod hp
  have hm : MeasurePreserving (pack n m)
      ((stdGaussian (Space n)).prod (stdGaussian (Space m))) (stdGaussian (Space (n+m))) :=
    ⟨(pack n m).measurable,pack_std n m⟩
  exact hm.comp (hu.comp hm.symm)

theorem diag_coord {k : ℕ} (u : Fin k → ℝ) (z : Space k) (i : Fin k) :
    diag (axes k) u z i = u i * z i := by
  simpa only [axes,EuclideanSpace.basisFun_inner] using diag_inner (axes k) u i z

theorem diag_lift (u : Fin (n+m) → ℝ) {c : ℝ} (hu : ∀ i, u (Fin.natAdd n i) = c)
    (z : Space (n+m)) : diag (axes (n+m)) u (L z) = L (diag (axes (n+m)) u z) := by
  have he (y : Space (n+m)) : sndMap n m (diag (axes (n+m)) u y) = c • sndMap n m y := by
    ext i
    change diag (axes (n+m)) u y (Fin.natAdd n i) = c * y (Fin.natAdd n i)
    rw [diag_coord,hu]
  apply (unstack n m).injective
  refine Prod.ext ?_ ?_
  · change fstMap n m (diag _ _ (L z)) = fstMap n m (L _)
    rw [lift_low]
    ext i
    change diag (axes (n+m)) u (L z) (Fin.castAdd m i) =
      diag (axes (n+m)) u z (Fin.castAdd m i)
    rw [diag_coord,diag_coord]
    exact congrArg (fun y : Space n => u (Fin.castAdd m i) * y i) (lift_low O z)
  · change sndMap n m (diag _ _ (L z)) = sndMap n m (L _)
    rw [he,lift_high,lift_high,he,map_smul]

variable {ι : Type} [Fintype ι] (p : Law ι) (x : ι → Space (n+m))

theorem lifted_mean (y : Space (n+m)) :
    mean p (L ∘ x) (L y) (L ∘ x) = L (mean p x y x) := by
  have hp (i : ι) : post p (L ∘ x) (L y) i = post p x y i := by
    simp only [post,atom,Entropy.pdf,Score.component,Score.density,Function.comp_apply,← map_sub,lift_norm]
  simp only [mean,hp,Function.comp_apply,map_sum,map_smul]

def residualVec (S : Fin (n+m) → ℝ) (a : ι) (z : Space (n+m)) :=
  let v := centers (axes (n+m)) x S
  v a + z - diag (axes (n+m)) (fun i => 1+S i) (mean p v (v a+z) v)

variable (S : Fin (n+m) → ℝ)

theorem residual_coord (a : ι) (z : Space (n+m)) (i : Fin (n+m)) :
    residualVec p x S a z i = R (axes (n+m)) p x S i a z := by
  simp only [residualVec,PiLp.sub_apply,diag_coord,R_mean,axes,EuclideanSpace.basisFun_inner]

theorem residual_lift {c : ℝ} (hs : ∀ i, S (Fin.natAdd n i) = c)
    (a : ι) (z : Space (n+m)) :
    residualVec p (L ∘ x) S a (L z) = L (residualVec p x S a z) := by
  have he : centers (axes (n+m)) (L ∘ x) S = L ∘ centers (axes (n+m)) x S := by
    funext j
    exact diag_lift O (fun i => (√(S i))⁻¹) (c := (√c)⁻¹) (fun i => by rw [hs]) (x j)
  simp only [residualVec,he,Function.comp_apply,← map_add,lifted_mean]
  rw [diag_lift O (fun i => 1+S i) (c := 1+c) (fun i => by rw [hs]),map_sub]

end Six.SyncJoin
