import Letters.Channel

/-! Concatenation of equal-length channel blocks. The Euclidean norm accounts
for the energy of all the blocks, and independent standard Gaussian noises
give exactly the standard Gaussian law at the combined length. -/

noncomputable section

namespace Letters.Operational

open MeasureTheory ProbabilityTheory Channel WithLp

/-- Concatenate the blocks in order, preserving the coordinates within each block. -/
def flatten (m n : ℕ) : (Fin m → Space n) ≃ₗ[ℝ] Space (m * n) where
  toFun x := toLp 2 (fun k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  invFun y i := toLp 2 (fun j => y (finProdFinEquiv (i, j)))
  left_inv x := by
    funext i
    ext j
    simp
  right_inv y := by
    ext k
    exact congrArg (fun l => y l) (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_flatten_sq {m n : ℕ} (x : Fin m → Space n) :
    ‖flatten m n x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq]
  rw [← finProdFinEquiv.sum_comp (fun k => (flatten m n x k) ^ 2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun p : Fin m × Fin n => (x p.1 p.2) ^ 2)
    (finProdFinEquiv.symm_apply_apply (i, j))

theorem measurable_flatten (m n : ℕ) : Measurable (flatten m n) :=
  (flatten m n).toLinearMap.continuous_of_finiteDimensional.measurable

theorem measurable_flatten_symm (m n : ℕ) : Measurable (flatten m n).symm :=
  (flatten m n).symm.toLinearMap.continuous_of_finiteDimensional.measurable

def flattenMeasurableEquiv (m n : ℕ) : (Fin m → Space n) ≃ᵐ Space (m * n) where
  toEquiv := (flatten m n).toEquiv
  measurable_toFun := measurable_flatten m n
  measurable_invFun := measurable_flatten_symm m n

private def flattenIso (m n : ℕ) : PiLp 2 (fun _ : Fin m => Space n) ≃ₗᵢ[ℝ] Space (m * n) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin m → Space n)).trans (flatten m n)
  norm_map' x := by
    change ‖flatten m n (ofLp x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_flatten_sq, PiLp.norm_sq_eq_of_L2]

private theorem map_blocks (m n : ℕ) :
    (Measure.pi (fun _ : Fin m => stdGaussian (Space n))).map (toLp 2) =
      stdGaussian (PiLp 2 (fun _ : Fin m => Space n)) := by
  apply Measure.ext_of_charFun (E := PiLp 2 (fun _ : Fin m => Space n))
  funext t
  simp_rw [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow,
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin m => Space n) t]
  simp [Finset.sum_div, neg_div]

theorem measurePreserving_flatten (m n : ℕ) :
    MeasurePreserving (flatten m n) (Measure.pi (fun _ : Fin m => stdGaussian (Space n)))
      (stdGaussian (Space (m * n))) := by
  refine ⟨measurable_flatten m n, ?_⟩
  change Measure.map (⇑(flattenIso m n) ∘ toLp 2) _ = _
  rw [← Measure.map_map (flattenIso m n).continuous.measurable
    (show Measurable (@toLp 2 (Fin m → Space n)) from
      (MeasurableEquiv.toLp 2 (Fin m → Space n)).measurable), map_blocks, stdGaussian_map]

theorem measurePreserving_flatten_symm (m n : ℕ) :
    MeasurePreserving (flatten m n).symm (stdGaussian (Space (m * n)))
      (Measure.pi (fun _ : Fin m => stdGaussian (Space n))) :=
  MeasurePreserving.symm (flattenMeasurableEquiv m n) (measurePreserving_flatten m n)

end Letters.Operational
