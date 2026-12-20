import Six.MeanDegradeMarginal
import Six.LowAxes

/-! If two linear readings account for exactly the energy of an onto
projection, they factor through that projection by an isometry. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory SyncJoin

variable {n r u m : ℕ}

theorem complement_onto {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (Space n)) (A : Finset ι) :
    Function.Surjective (FrameLabel.project e Aᶜ) := by
  intro z
  obtain ⟨x,hx⟩ := (LowAxes.split e A).surjective (z,0)
  exact ⟨x,congrArg Prod.fst hx⟩

private theorem factor (H : Space n →ₗ[ℝ] Space r) (T : Space n →ₗ[ℝ] Space u)
    (hs : Function.Surjective H) (hd : r = u) (hn : ∀ z, ‖T z‖ = ‖H z‖) :
    ∃ E : Space r ≃ₗᵢ[ℝ] Space u, ∀ z, E (H z) = T z := by
  obtain ⟨g,hg⟩ := H.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have he : Function.RightInverse g H := LinearMap.ext_iff.mp hg
  let L : Space r →ₗᵢ[ℝ] Space u :=
    { toLinearMap := T.comp g
      norm_map' := fun x => (hn (g x)).trans (congrArg norm (he x)) }
  have hf : Module.finrank ℝ (Space r) = Module.finrank ℝ (Space u) := by rw [hd]
  have ho : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf
      (f := L.toLinearMap)).mp L.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L ho,fun z => ?_⟩
  change T (g (H z)) = T z
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,hn,map_sub,he,sub_self,norm_zero]

structure PairChange (H : Space n →ₗ[ℝ] Space r) (B : Space n →ₗ[ℝ] Space u)
    (Z : Space n →ₗ[ℝ] Space m) where
  equiv : Space r ≃ᵐ Space u × Space m
  read : ∀ z, equiv (H z) = (B z,Z z)
  add : ∀ x y, equiv (x+y) = equiv x + equiv y
  smul : ∀ (a : ℝ) x, equiv (a • x) = a • equiv x
  norm : ∀ z, ‖(equiv z).1‖^2 + ‖(equiv z).2‖^2 = ‖z‖^2
  normal_map : ∀ t, (normal r t).map equiv = (normal u t).prod (normal m t)

def pairChange (H : Space n →ₗ[ℝ] Space r) (B : Space n →ₗ[ℝ] Space u)
    (Z : Space n →ₗ[ℝ] Space m) (hs : Function.Surjective H) (hd : r = u + m)
    (hn : ∀ z, ‖B z‖^2 + ‖Z z‖^2 = ‖H z‖^2) : PairChange H B Z := by
  let T := (unstack u m).symm.toLinearEquiv.toLinearMap.comp (B.prod Z)
  have ht (z) : ‖T z‖ = ‖H z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (stack_sq (B z) (Z z)).trans (hn z)
  let E := (factor H T hs hd ht).choose
  have he : ∀ z, E (H z) = T z := (factor H T hs hd ht).choose_spec
  let F := E.toMeasurableEquiv.trans (pack u m).symm
  have hr (z) : F (H z) = (B z,Z z) := by
    change unstack u m (E (H z)) = _
    rw [he]
    exact (unstack u m).apply_symm_apply _
  refine ⟨F,hr,?_,?_,?_,?_⟩
  · intro x y
    change unstack u m (E (x+y)) = unstack u m (E x) + unstack u m (E y)
    rw [map_add,map_add]
  · intro a x
    change unstack u m (E (a • x)) = a • unstack u m (E x)
    rw [map_smul,map_smul]
  · intro z
    obtain ⟨x,rfl⟩ := hs z
    rw [hr]
    exact hn x
  · intro t
    exact (((MeanDegrade.stack_noise u m t).symm (pack u m)).comp
      (MeanDegrade.normal_map E t)).map_eq

end Six.OutputSecond
