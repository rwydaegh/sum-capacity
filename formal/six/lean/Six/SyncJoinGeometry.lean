import Six.SyncJoinAxes
import Six.SyncJoinRotate
import Six.SyncJoinScore

/-! Disclosure only decreases the covariance form in the low block.
The high block is preserved, including its lower covariance bound,
even after a new basis is chosen for every disclosed word. -/

noncomputable section
namespace Six.SyncJoin
open Letters Letters.Channel Letters.Entropy Real Sync SyncGradient Finset
open scoped RealInnerProductSpace

variable {n m : ℕ} (Z : Word (n+m)) (O : Space m ≃ₗᵢ[ℝ] Space m)
  {ρ ρ₀ M : ℝ}

def lowForm (n m : ℕ) (Z : Word (n+m)) (u : Fin n → ℝ) :=
  ∑ a, Z.p.prob a * (∑ j, u j * Z.X a (Fin.castAdd m j))^2

def highForm (n m : ℕ) (Z : Word (n+m)) (v : Space m) :=
  ∑ a, Z.p.prob a * ⟪v,sndMap n m (Z.X a)⟫^2

theorem high_coord_form (v : Space m) :
    highForm n m Z v =
      ∑ a, Z.p.prob a * (∑ j, v j * Z.X a (Fin.natAdd n j))^2 := by
  refine sum_congr rfl fun a _ => congrArg (fun t => Z.p.prob a * t^2) ?_
  rw [← (axes m).sum_inner_mul_inner]
  simp only [axes, EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner]
  rfl

theorem norm_sq_coord (v : Space m) : ‖v‖^2 = ∑ i, v i^2 := by
  rw [← (axes m).sum_sq_inner_right]
  simp only [axes, EuclideanSpace.basisFun_inner]

theorem low_form_rotate (u : Fin n → ℝ) : lowForm n m (rotate O Z) u = lowForm n m Z u := by
  have he (a : Z.I) (j : Fin n) : (rotate O Z).X a (Fin.castAdd m j) = Z.X a (Fin.castAdd m j) :=
    congrArg (fun v : Space n => v j) (rotate_low O Z a)
  refine sum_congr rfl fun a _ => congrArg (fun t => Z.p.prob a * t^2) ?_
  exact sum_congr rfl fun j _ => congrArg (u j * ·) (he a j)

theorem high_form_rotate (v : Space m) : highForm n m (rotate O Z) v = highForm n m Z (O.symm v) := by
  refine sum_congr rfl fun a _ => congrArg (fun t => Z.p.prob a * t^2) ?_
  refine (congrArg (fun y => ⟪v,y⟫) (rotate_high O Z a)).trans ?_
  rw [← O.inner_map_map (O.symm v) (sndMap n m (Z.X a)), O.apply_symm_apply]

theorem low_cov (hl : ∀ u, lowForm n m Z u ≤ ρ * ∑ i, u i^2) :
    CovLe (axes (n+m)) Z.p Z.X (lows n m) ρ := by
  intro u
  simp only [low_sum, axes, EuclideanSpace.basisFun_inner]
  exact hl (fun i => u (Fin.castAdd m i))

theorem high_cov (hh : ∀ v, highForm n m Z v ≤ M * ‖v‖^2) :
    CovLe (axes (n+m)) Z.p Z.X (highs n m) M := by
  intro u
  have h := hh (WithLp.toLp 2 (fun j => u (Fin.natAdd n j)))
  rw [norm_sq_coord, high_coord_form] at h
  simp only [high_sum, axes, EuclideanSpace.basisFun_inner]
  exact h

theorem high_lower (hh : ∀ v, ρ₀ * ‖v‖^2 ≤ highForm n m Z v) :
    ∀ i ∈ highs n m, ρ₀ ≤ C (axes (n+m)) Z.p Z.X i i := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  have h := hh (axes m j)
  rw [(axes m).norm_eq_one, one_pow, mul_one] at h
  change ρ₀ ≤ C (axes (n+m)) Z.p Z.X (Fin.natAdd n j) (Fin.natAdd n j)
  simp only [C_diag,HeatBlocks.energy,inner_snd]
  exact h

namespace Setup
variable (s : Setup n m) {α : Type} [Fintype α] (l : Label.Split Z.p α)

theorem high_form_label (v : Space m) :
    highForm n m (SyncLabel.residual s.L Z l) v = highForm n m Z v := by
  change (∑ a, (SyncLabel.joint l).prob a *
    ⟪v,right (n := n) (m := m) (SyncLabel.residual s.L Z l) a⟫^2) = _
  rw [residual_high]
  exact SyncLabel.joint_word_sum Z l (fun a => ⟪v,sndMap n m (Z.X a)⟫^2)

def test (u : Fin n → ℝ) : Space (n+m) :=
  ∑ i, (u i / √(s.a i)) • axes (n+m) (Fin.castAdd m i)

theorem test_displacement (u : Fin n → ℝ) (a : Z.I) :
    ⟪s.test u,SyncLabel.displacement s.L Z a⟫ = ∑ i, u i * Z.X a (Fin.castAdd m i) := by
  unfold test
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,axes, EuclideanSpace.basisFun_inner,SyncLabel.displacement_coord,
    L,cat_left,SyncLabel.scale]
  change u i / √(s.a i) * (√(s.a i) * Z.X a (Fin.castAdd m i)) = _
  rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr (s.a_pos i)).ne']

theorem low_form_label (u : Fin n → ℝ) :
    lowForm n m (SyncLabel.residual s.L Z l) u ≤ lowForm n m Z u := by
  have h := SyncLabel.displacement_covariance_le s.L Z l (s.test u)
  have he (W : Word (n+m)) :
      (∑ a, W.p.prob a * ⟪s.test u,SyncLabel.displacement s.L W a⟫^2) = lowForm n m W u := by
    simp only [test_displacement,lowForm]
  rw [← he, ← he]
  exact h

end Setup
end Six.SyncJoin
