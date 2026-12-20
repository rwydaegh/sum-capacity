import Six.SyncJoinFinite
import Six.FrameCov
import Six.SyncJoinObserve

/-! A rotation confined to the high coordinates diagonalizes the
covariance used in the fast estimate. All three measured costs are
unchanged. No rotation of the two lower blocks is needed. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real Finset
open scoped RealInnerProductSpace

variable {n m : ℕ}

theorem fst_stack (x : Space n) (y : Space m) : fstMap n m (stack x y) = x :=
  congrArg Prod.fst ((unstack n m).apply_symm_apply (x,y))

theorem stack_snd (x : Space n) (y : Space m) : sndMap n m (stack x y) = y :=
  congrArg Prod.snd ((unstack n m).apply_symm_apply (x,y))

variable (O : Space m ≃ₗᵢ[ℝ] Space m)

theorem normal_rotate (h : ℝ) : MeasurePreserving O (normal m h) (normal m h) := by
  refine ⟨O.continuous.measurable, ?_⟩
  have hm : Measurable (fun z : Space m => √h • z) := measurable_id.const_smul (√h)
  rw [normal, Measure.map_map O.continuous.measurable hm]
  conv_rhs => rw [← stdGaussian_map O, Measure.map_map hm O.continuous.measurable]
  simp only [Function.comp_def, map_smul]

theorem marginal_rotate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : Ω → Space m} (hx : Measurable x) (p h : ℝ) :
    marginal μ (O ∘ x) p h = marginal μ x p h := by
  have hp := (MeasurePreserving.id μ).prod (normal_rotate O h)
  let J := (μ.prod (normal m h)).map (side x)
  have he : J.map O = (μ.prod (normal m h)).map (side (O ∘ x)) := by
    unfold J
    rw [Measure.map_map O.continuous.measurable (side_meas hx)]
    conv_rhs => rw [← hp.map_eq, Measure.map_map (side_meas (O.continuous.measurable.comp hx)) hp.measurable]
    congr 1
    funext z
    exact map_add O _ _
  have hj : IsFiniteMeasure J := by unfold J; infer_instance
  have hk := kl_rearrange J (normal m (p+h)) O.toMeasurableEquiv
  change _ = klDiv (J.map O) ((normal m (p+h)).map O) at hk
  rw [he, (normal_rotate O _).map_eq] at hk
  exact congrArg (fun u => 2 * u.toReal) hk.symm

def liftHigh (n : ℕ) (O : Space m ≃ₗᵢ[ℝ] Space m) : Space (n+m) →L[ℝ] Space (n+m) :=
  (unstack n m).symm.toContinuousLinearMap.comp
    ((fstMap n m).prod (O.toContinuousLinearEquiv.toContinuousLinearMap.comp (sndMap n m)))

def rotate (Z : Word (n+m)) : Word (n+m) where
  I := Z.I
  p := Z.p
  X := liftHigh n O ∘ Z.X
  centered := by simp only [Function.comp_apply, ← map_smul, ← map_sum, Z.centered, map_zero]

variable (Z : Word (n+m))

theorem rotate_low (a : Z.I) : fstMap n m ((rotate O Z).X a) = fstMap n m (Z.X a) :=
  fst_stack _ _

theorem rotate_high (a : Z.I) : sndMap n m ((rotate O Z).X a) = O (sndMap n m (Z.X a)) :=
  stack_snd _ _

def upperWord (n m : ℕ) (Z : Word (n+m)) : Word m where
  I := Z.I
  p := Z.p
  X := sndMap n m ∘ Z.X
  centered := by simp only [Function.comp_apply, ← map_smul, ← map_sum, Z.centered, map_zero]

def rotation (n m : ℕ) (Z : Word (n+m)) :=
  (FrameCov.basis (upperWord n m Z) 1).repr

theorem diagonalized (i j : Fin m) (hne : j ≠ i) :
    let V := rotate (rotation n m Z) Z
    SyncGradient.C (axes (n+m)) V.p V.X (Fin.natAdd n i) (Fin.natAdd n j) = 0 := by
  let z := upperWord n m Z
  let e := FrameCov.basis z 1
  let V := rotate (rotation n m Z) Z
  have hu (k : Fin m) (a : Z.I) :
      ⟪axes (n+m) (Fin.natAdd n k),V.X a⟫ = ⟪e k,z.X a⟫ := by
    rw [axes, EuclideanSpace.basisFun_inner]
    change sndMap n m ((rotate (rotation n m Z) Z).X a) k = _
    rw [rotate_high]
    exact OrthonormalBasis.repr_apply_apply e _ _
  have he : ⟪e i,FrameCov.sigma z 1 (e j)⟫ = 0 := by
    rw [FrameCov.eigen z 1 j, real_inner_smul_right, e.inner_eq_ite, ite_eq_right (Ne.symm hne), mul_zero]
  rw [FrameCov.sigma_inner, one_mul, Word.cov_inner] at he
  change SyncGradient.C (axes (n+m)) V.p V.X _ _ = _
  refine Eq.trans ?_ he
  refine sum_congr rfl fun a _ => ?_
  exact congrArg (Z.p.prob a * ·) (congrArg₂ (· * ·) (hu i a) (hu j a))

namespace Setup
variable (s : Setup n m)

theorem rotated_displacement (a : Z.I) :
    SyncLabel.displacement s.L (rotate O Z) a = SyncLabel.displacement s.L Z a := by
  refine (s.offset_word (rotate O Z) a).symm.trans (Eq.trans ?_ (s.offset_word Z a))
  rw [offset_stack, offset_stack, rotate_low]

theorem rotated_power :
    SyncLabel.power s.L (rotate O Z) = SyncLabel.power s.L Z := by
  rw [SyncLabel.power_eq, SyncLabel.power_eq]
  exact sum_congr rfl fun a _ => congrArg (fun y => Z.p.prob a * ‖y‖^2)
    (s.rotated_displacement O Z a)

private theorem row_cross (W : Word (n+m)) (i : Fin (n+m)) :
    (∑ j, (∑ a, W.p.prob a * (SyncLabel.displacement s.L W a i *
      ⟪axes m j, right (n := n) (m := m) W a⟫))^2) =
      ‖∑ a, (W.p.prob a * SyncLabel.displacement s.L W a i) • sndMap n m (W.X a)‖^2 := by
  rw [← (axes m).sum_sq_inner_right]
  simp only [inner_sum, real_inner_smul_right, mul_assoc]
  rfl

theorem rotated_cov : s.wordCov (rotate O Z) = s.wordCov Z := by
  unfold wordCov SyncComplement.cross
  refine sum_congr rfl fun i _ => ?_
  rw [row_cross, row_cross]
  have he (a : Z.I) :
      ((rotate O Z).p.prob a * SyncLabel.displacement s.L (rotate O Z) a i) •
        sndMap n m ((rotate O Z).X a) =
      O ((Z.p.prob a * SyncLabel.displacement s.L Z a i) • sndMap n m (Z.X a)) := by
    rw [rotate_high, rotated_displacement, map_smul]
    rfl
  let v := fun a => (Z.p.prob a * SyncLabel.displacement s.L Z a i) • sndMap n m (Z.X a)
  have hw : (∑ a, ((rotate O Z).p.prob a * SyncLabel.displacement s.L (rotate O Z) a i) •
      sndMap n m ((rotate O Z).X a)) = O (∑ a : Z.I, v a) := by
    rw [map_sum]
    exact sum_congr rfl fun a _ => he a
  rw [hw,O.norm_map]

end Setup
end Six.SyncJoin
