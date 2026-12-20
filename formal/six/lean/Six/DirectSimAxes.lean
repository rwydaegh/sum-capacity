import Six.LowAxes
import Six.FineBlockNoise

/-! Gaussian coordinates on orthogonal subspaces outside a discarded block.
The two projections can use a different basis from the discarded block. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FineRotation
  Finset FrameLabel
open scoped RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : OrthonormalBasis ι ℝ (Space n)) (A : Finset ι)
    (e : OrthonormalBasis κ ℝ (Space n)) (S T : Finset κ)
    (B : ℝ)

local notation "U" => Space (Fintype.card (Aᶜ : Finset ι))
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T

/-- Fill only the missing coordinates with zeros. -/
def restore (v : U) : Space n := (LowAxes.split f A).symm (v,0)

theorem restore_meas : Measurable (restore f A) :=
  (LowAxes.split f A).symm.measurable.comp (measurable_id.prodMk measurable_const)

omit [DecidableEq κ] in
theorem restore_project (h : ∀ i ∈ S, ∀ j ∈ A, ⟪e i,f j⟫ = 0) (z : Space n) :
    project e S (restore f A (project f Aᶜ z)) = project e S z := by
  have he : restore f A (project f Aᶜ z) =
      diag f (fun i => if i ∈ A then 0 else 1) z := by
    apply (LowAxes.split f A).injective
    rw [restore,MeasurableEquiv.apply_symm_apply,LowAxes.split_mask]
    rfl
  rw [he]
  ext i
  let k := (Fintype.equivFin S).symm i
  change ⟪e k.val, diag f _ z⟫ = ⟪e k.val,z⟫
  rw [← f.sum_inner_mul_inner, ← f.sum_inner_mul_inner (e k.val) z]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_inner]
  by_cases hj : j ∈ A
  · rw [h _ k.property j hj, zero_mul, zero_mul]
  · rw [ite_eq_right hj, one_mul]

theorem split_normal :
    MeasurePreserving (LowAxes.split f A) (normal n B)
      ((normal (Fintype.card (Aᶜ : Finset ι)) B).prod (normal (Fintype.card A) B)) := by
  refine ⟨(LowAxes.split f A).measurable, ?_⟩
  rw [← FineBlock.gaussian_const f B,LowAxes.factor,
    LowAxes.block_normal _ _ (q := B) (fun _ _ => rfl),
    LowAxes.block_normal _ _ (q := B) (fun _ _ => rfl)]

omit [DecidableEq κ] in
theorem project_normal :
    MeasurePreserving (project e S) (normal n B) (normal l B) := by
  classical
  refine ⟨(project e S).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [← FineBlock.gaussian_const e B,LowAxes.project_law,
    LowAxes.block_normal _ _ (q := B) (fun _ _ => rfl)]

variable {G : Type} [MeasurableSpace G]

theorem from_complement {g : U → G} {h : Space n → G} {ρ : Measure G}
    (hg : Measurable g) (he : ∀ z, g (project f Aᶜ z) = h z)
    (hh : MeasurePreserving h (normal n B) ρ) :
    MeasurePreserving g (normal (Fintype.card (Aᶜ : Finset ι)) B) ρ := by
  have hn := project_normal f Aᶜ B
  refine ⟨hg, ?_⟩
  rw [← hn.map_eq,Measure.map_map hg hn.measurable,show g ∘ project f Aᶜ = h from funext he]
  exact hh.map_eq

/-- Two disjoint sets of own-frame indices use independent noises. -/
theorem independent (hd : Disjoint S T) :
    MeasurePreserving (fun z => (project e S z, project e T z))
      (normal n B) ((normal l B).prod (normal m B)) := by
  let g := project e S ∘ restore e T
  have hg : Measurable g :=
    (project e S).continuous_of_finiteDimensional.measurable.comp (restore_meas e T)
  have he : ∀ z, g (project e Tᶜ z) = project e S z := restore_project e T e S
    (fun i hi j hj => e.orthonormal.2 (fun h => disjoint_left.mp hd hi (h.symm ▸ hj)))
  have hp := from_complement e T B hg he (project_normal e S B)
  have hm := (hp.prod (MeasurePreserving.id (normal m B))).comp (split_normal e T B)
  have heq : Prod.map g id ∘ LowAxes.split e T =
      fun z => (project e S z,project e T z) := by
    funext z
    exact Prod.ext (he z) rfl
  rw [heq] at hm
  exact hm

def recover (v : U) := (project e S (restore f A v),project e T (restore f A v))

omit [DecidableEq κ] in
theorem recover_meas : Measurable (recover f A e S T) :=
  ((project e S).continuous_of_finiteDimensional.measurable.comp (restore_meas f A)).prodMk
    ((project e T).continuous_of_finiteDimensional.measurable.comp (restore_meas f A))

variable (hs : ∀ i ∈ S, ∀ j ∈ A, ⟪e i,f j⟫ = 0)
    (ht : ∀ i ∈ T, ∀ j ∈ A, ⟪e i,f j⟫ = 0)

include hs ht in
omit [DecidableEq κ] in
theorem recover_signal (z : Space n) :
    recover f A e S T (project f Aᶜ z) = (project e S z, project e T z) :=
  Prod.ext (restore_project f A e S hs z) (restore_project f A e T ht z)

include hs ht in
theorem recover_noise (hd : Disjoint S T) :
    MeasurePreserving (recover f A e S T) (normal (Fintype.card (Aᶜ : Finset ι)) B)
      ((normal l B).prod (normal m B)) :=
  from_complement f A B (recover_meas f A e S T) (recover_signal f A e S T hs ht)
    (independent e S T B hd)

omit [DecidableEq κ] in
theorem recover_add (z y : U) :
    recover f A e S T (z+y) = recover f A e S T z + recover f A e S T y := by
  have he : restore f A (z+y) = restore f A z + restore f A y := by
    apply (LowAxes.split f A).injective
    rw [LowAxes.split_add]
    simp only [restore,MeasurableEquiv.apply_symm_apply,Prod.mk_add_mk,zero_add]
  rw [recover,he,map_add,map_add]
  rfl

end Six.DirectSim
