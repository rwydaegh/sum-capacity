import Six.FrameLabel
import Six.HeatBlocksLaw

/-! Splitting a diagonal Gaussian into complementary coordinates and a
selected block. Both blocks retain the order of FrameLabel.project. -/

noncomputable section
namespace Six.LowAxes

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory WithLp
open HeatBlocks FineRotation Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ) (B : κ → ℝ)

local notation "U" => Space (Fintype.card ((Aᶜ : Finset κ)))
local notation "V" => Space (Fintype.card A)

/-- Complementary axes first, selected axes second. -/
def coordinates : Space n ≃ₗᵢ[ℝ] WithLp 2 (U × V) := by
  let L : Space n →ₗᵢ[ℝ] WithLp 2 (U × V) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
        ((FrameLabel.project e Aᶜ).prod (FrameLabel.project e A))
      norm_map' := by
        intro z
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [prod_norm_sq_eq_of_L2]
        exact FrameLabel.orthogonal e A z }
  refine LinearIsometryEquiv.ofSurjective L ?_
  have hd : Module.finrank ℝ (Space n) = Module.finrank ℝ (WithLp 2 (U × V)) := by
    rw [(WithLp.linearEquiv 2 ℝ (U × V)).finrank_eq, Module.finrank_prod]
    simpa only [Space, finrank_euclideanSpace_fin] using (FrameLabel.dimensions e A).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := L.toLinearMap)).mp L.injective

def split : Space n ≃ᵐ U × V :=
  (coordinates e A).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (U × V)).symm

theorem split_apply (z : Space n) :
    split e A z = (FrameLabel.project e Aᶜ z, FrameLabel.project e A z) := rfl

theorem split_add (x y : Space n) :
    split e A (x+y) = split e A x + split e A y := by
  simp only [split_apply,map_add]
  rfl

theorem split_mask (z : Space n) :
    split e A (diag e (fun l => if l ∈ A then 0 else 1) z) = ((split e A z).1,0) := by
  refine Prod.ext ?_ ?_
  · ext i
    let l := (Fintype.equivFin (↥(Aᶜ : Finset κ))).symm i
    change ⟪e l.val, diag e _ z⟫ = ⟪e l.val, z⟫
    rw [diag_inner,ite_eq_right (mem_compl.mp l.property),one_mul]
  · ext i
    let l := (Fintype.equivFin A).symm i
    change ⟪e l.val, diag e _ z⟫ = 0
    rw [diag_inner,ite_eq_left l.property,zero_mul]

theorem standard :
    MeasurePreserving (split e A) (stdGaussian (Space n))
      ((stdGaussian U).prod (stdGaussian V)) := by
  refine ⟨(split e A).measurable, ?_⟩
  apply charFun_eq_prod_iff.mp
  intro t
  have hm : Measurable (toLp 2 : U × V → WithLp 2 (U × V)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [Measure.map_map hm (split e A).measurable]
  change charFun ((stdGaussian (Space n)).map (coordinates e A)) t = _
  rw [stdGaussian_map,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,
    ← Complex.exp_add]
  have he := congrArg (fun r : ℝ => (r : ℂ)) (prod_norm_sq_eq_of_L2 t)
  simp only [WithLp.fst, WithLp.snd] at he
  push_cast at he
  congr 1
  linear_combination -he / 2

def block : Measure V :=
  gaussian (EuclideanSpace.basisFun (Fin (Fintype.card A)) ℝ)
    (fun i => B ((Fintype.equivFin A).symm i).val)

instance block_probability : IsProbabilityMeasure (block A B) := by
  unfold block
  infer_instance

omit [Fintype κ] [DecidableEq κ] in
theorem block_congr {B C : κ → ℝ} (h : ∀ i ∈ A, B i = C i) :
    block A B = block A C := by
  unfold block
  congr 1
  funext i
  exact h _ ((Fintype.equivFin A).symm i).property

omit [Fintype κ] [DecidableEq κ] in
theorem block_normal {q : ℝ} (hq : ∀ i ∈ A, B i = q) :
    block A B = normal (Fintype.card A) q := by
  rw [block_congr A (C := fun _ => q) hq, block, gaussian, normal]
  congr 1
  funext z
  exact diag_const _ _ _

omit [DecidableEq κ] in
private theorem projected_root (z : Space n) :
    FrameLabel.project e A (rootMap e B z) =
      rootMap (EuclideanSpace.basisFun (Fin (Fintype.card A)) ℝ)
        (fun i => B ((Fintype.equivFin A).symm i).val) (FrameLabel.project e A z) := by
  ext i
  let l := (Fintype.equivFin A).symm i
  let b := EuclideanSpace.basisFun (Fin (Fintype.card A)) ℝ
  have hb (v : V) : ⟪b i, v⟫ = v i := by rw [← OrthonormalBasis.repr_apply_apply]; rfl
  conv_rhs => rw [← hb]
  change ⟪e l.val, rootMap e B z⟫ =
    ⟪b i, rootMap b (fun j => B ((Fintype.equivFin A).symm j).val) (FrameLabel.project e A z)⟫
  rw [rootMap,rootMap,diag_inner,diag_inner]
  rw [hb]
  rfl

theorem factor :
    (gaussian e B).map (split e A) = (block Aᶜ B).prod (block A B) := by
  let f (S : Finset κ) := rootMap (EuclideanSpace.basisFun (Fin (Fintype.card S)) ℝ)
    (fun i => B ((Fintype.equivFin S).symm i).val)
  have he : ⇑(split e A) ∘ ⇑(rootMap e B) = Prod.map (f Aᶜ) (f A) ∘ ⇑(split e A) := by
    funext z
    exact Prod.ext (projected_root e Aᶜ B z) (projected_root e A B z)
  rw [gaussian, Measure.map_map (split e A).measurable (rootMap e B).continuous.measurable,
    he, ← Measure.map_map ((f Aᶜ).continuous.measurable.prodMap (f A).continuous.measurable)
      (split e A).measurable, (standard e A).map_eq]
  exact (Measure.map_prod_map _ _ (f Aᶜ).continuous.measurable (f A).continuous.measurable).symm

theorem factor_normal {q : ℝ} (hq : ∀ i ∈ A, B i = q) :
    (gaussian e B).map (split e A) = (block Aᶜ B).prod (normal (Fintype.card A) q) := by
  rw [factor,block_normal A B hq]

theorem project_law :
    (gaussian e B).map (FrameLabel.project e A) = block A B := by
  have he := congrArg Measure.snd (factor e A B)
  rw [Measure.snd_prod,Measure.snd,Measure.map_map measurable_snd (split e A).measurable] at he
  exact he

theorem complement_law :
    (gaussian e B).map (FrameLabel.project e Aᶜ) = block Aᶜ B :=
  project_law e Aᶜ B

end Six.LowAxes
