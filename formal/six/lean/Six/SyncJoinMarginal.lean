import Six.SyncJoinScore
import Six.SyncJoinCosts
import Six.HeatBlocksContraction

/-! Marginal information on the high block is controlled by its
separate residual at clock time zero. Only the high coordinates need
to have heat one at this time. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real Finset FineDiagonal
open scoped ENNReal RealInnerProductSpace

variable {n m : ℕ} {ι : Type} [Fintype ι]
    (p : Law ι) (x : ι → Space (n+m)) (S : Fin (n+m) → ℝ)

local notation "L" => sndMap n m

omit [Fintype ι] in
theorem centers_high (hs : ∀ j : Fin m, S (Fin.natAdd n j) = 1) :
    L ∘ centers (axes (n+m)) x S = centers (axes m) (L ∘ x) (fun _ => 1) := by
  funext a
  apply (axes m).repr.injective
  ext i
  rw [Function.comp_apply, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, ← inner_snd, centers, centers,
    FineRotation.diag_inner, FineRotation.diag_inner, hs, inner_snd]
  rfl

theorem J_projection (hs : ∀ j : Fin m, S (Fin.natAdd n j) = 1) (j : Fin m) :
    J (axes m) p (L ∘ x) (fun _ => 1) (fun _ => 1) j ≤
      J (axes (n+m)) p x (fun _ => 1) S (Fin.natAdd n j) := by
  have ha := score_projection (n := n) p (centers (axes (n+m)) x S) j
  rw [centers_high x S hs] at ha
  have hu : energy (axes m) p (L ∘ x) j = energy (axes (n+m)) p x (Fin.natAdd n j) := by
    simp only [energy, Function.comp_apply, inner_snd]
  have ht : 0 < S (Fin.natAdd n j) := by rw [hs]; exact one_pos
  rw [J_eq (axes m) p (L ∘ x) (fun _ => 1) (fun _ => 1) j one_pos (by norm_num),
    J_eq (axes (n+m)) p x (fun _ => 1) S (Fin.natAdd n j) ht (by positivity),
    F_eq (axes m) p (L ∘ x) (fun _ => 1) j one_pos,
    F_eq (axes (n+m)) p x S (Fin.natAdd n j) ht, hs, div_one, div_one, hu]
  exact add_le_add (sub_le_sub ha le_rfl) le_rfl

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem marginal_D (y : ι → Space m) {h : ℝ} (hh : 0 < h) :
    marginal p.dist y 1 h = D (axes m) p y (fun _ => 1) (fun _ => h) := by
  have hl : (p.dist.prod (GaussianInputs.normal m h)).map (side y) =
      HeatBlocks.law (axes m) p y (fun _ => h) := by
    have hu : MeasurePreserving (fun z : Space m => √h • z)
        (stdGaussian (Space m)) (GaussianInputs.normal m h) :=
      ⟨measurable_id.const_smul (√h), rfl⟩
    have hs := (MeasurePreserving.id p.dist).prod hu
    rw [← hs.map_eq, Measure.map_map (side_meas (measurable_of_finite y)) hs.measurable,
      HeatBlocks.law]
    congr 1
    funext z
    simp only [Function.comp_apply, side, rootMap, FineRotation.diag_const]
    rfl
  have hp := add_pos one_pos hh
  have hd := D_nonneg (axes m) p y (fun _ => 1) (fun _ => h) (fun _ => hh) (fun _ => hp)
  rw [marginal, hl, ← FineBlock.gaussian_const (axes m) (1+h),
    D_kl _ _ _ (fun _ => 1) _ (fun _ => hh) (fun _ => hp),
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem marginal_decay (y : ι → Space m) :
    marginal p.dist y 1 1.6 ≤ 2 * ∑ j, J (axes m) p y (fun _ => 1) (fun _ => 1) j := by
  have hj := D_le_mul_J (axes m) p y (fun _ => 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => by norm_num) (c := 2) (fun _ => by norm_num)
  have hc := contraction (axes m) p y (fun _ => 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => by norm_num) (c := 2) (fun _ => by norm_num)
    (t := 0.6) (by norm_num)
  have hn := D_nonneg (axes m) p y (fun _ => 1) (fun _ => 1.6)
    (fun _ => by norm_num) (fun _ => by norm_num)
  rw [marginal_D p y (by norm_num)]
  rw [show (1:ℝ)+0.6 = 1.6 by norm_num] at hc
  linarith only [hc,hn,hj]

theorem marginal_fast (hs : ∀ j : Fin m, S (Fin.natAdd n j) = 1) :
    marginal p.dist (L ∘ x) 1 1.6 ≤
      (∑ j : Fin m, SyncGradient.e_sq (axes (n+m)) p x S (Fin.natAdd n j)) / 2 := by
  refine (marginal_decay p (L ∘ x)).trans ?_
  rw [mul_sum, Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [SyncGradient.e_sq_fisher _ _ _ _ _ (by rw [hs]; exact one_pos), hs]
  linarith only [J_projection p x S hs j]

end Six.SyncJoin
