import Six.FrameCleanRef
import Letters.SideEntropy

/-!
# Removing pure noise coordinates from the residual divergence

Within a class the masked signal vanishes in the private coordinates.
Their entropy is exactly their Gaussian cross entropy. We retain the
common coordinates in the physical order used by both disclosures.
-/
noncomputable section
namespace Six.ResidualProject

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open Finset MeasureTheory ProbabilityTheory Real WithLp
open scoped RealInnerProductSpace Classical

section Split

variable {n m : ℕ} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (E : Finset (Fin n)) (h : Fin m ≃ ↥E)

def read : Space n →ₗ[ℝ] Space m where
  toFun z := toLp 2 (fun i => ⟪e (h i).val, z⟫)
  map_add' x y := by ext; simp [inner_add_right]
  map_smul' c x := by ext; simp [real_inner_smul_right]

theorem read_sq (z : Space n) :
    ‖read e E h z‖ ^ 2 = ∑ i ∈ E, ⟪e i, z⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Equiv.sum_comp h (fun i : E => ⟪e i.val, z⟫ ^ 2)).trans
    (E.sum_attach (fun i => ⟪e i, z⟫ ^ 2))

include h in
private theorem dims : Fintype.card (↥(Eᶜ : Finset (Fin n))) + m = n := by
  have hh : m = Fintype.card E := by simpa only [Fintype.card_fin] using Fintype.card_congr h
  rw [hh, Fintype.card_coe, Fintype.card_coe, card_compl_add_card, Fintype.card_fin]

private def splitMap : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space (Fintype.card (↥(Eᶜ : Finset (Fin n)))) × Space m) := by
  let L : Space n →ₗᵢ[ℝ] WithLp 2 (Space (Fintype.card (↥(Eᶜ : Finset (Fin n)))) × Space m) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
        ((FrameLabel.project e Eᶜ).prod (read e E h))
      norm_map' := by
        intro z
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [prod_norm_sq_eq_of_L2]
        change ‖FrameLabel.project e Eᶜ z‖^2 + ‖read e E h z‖^2 = _
        rw [FrameLabel.project_energy, read_sq, add_comm, sum_add_sum_compl, e.sum_sq_inner_right] }
  refine LinearIsometryEquiv.ofSurjective L ?_
  have hd : Module.finrank ℝ (Space n) =
      Module.finrank ℝ (WithLp 2 (Space (Fintype.card (↥(Eᶜ : Finset (Fin n)))) × Space m)) := by
    rw [(WithLp.linearEquiv 2 ℝ (_ × _)).finrank_eq, Module.finrank_prod]
    simpa only [Space, finrank_euclideanSpace_fin] using (dims E h).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := L.toLinearMap)).mp L.injective

private theorem side_zero (p : Law ι) (s : ℝ) (y : Space n) :
    sideWeights s p (0 : ι → Space n) y = p := by
  have he : units s (0 : ι → Space n) = 0 := by ext; simp [units]
  have hp (z : Space n) : pdf p (0 : ι → Space n) z = GaussianList.pdf 1 z := by
    change (∑ i, atom p (0 : ι → Space n) i z) = _
    simp only [GaussianBlock.atom_eq, Pi.zero_apply, sub_zero, ← sum_mul, p.total, one_mul]
  have hprob : (sideWeights s p (0 : ι → Space n) y).prob = p.prob := by
    funext i
    change atom p (units s (0 : ι → Space n)) i _ / pdf p (units s (0 : ι → Space n)) _ = _
    rw [he, div_eq_iff (pdf_pos _ _ _).ne', hp, GaussianBlock.atom_eq, Pi.zero_apply, sub_zero]
  have heq : ∀ a b : Law ι, a.prob = b.prob → a = b := by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ (hab : a = b)
    cases hab
    rfl
  exact heq _ _ hprob

private theorem H_zero (p : Law ι) {t : ℝ} (ht : 0 < t) :
    Heat.H p (0 : ι → Space n) t = n * log t := by
  have he : units (√t) (0 : ι → Space n) = 0 := by ext; simp [units]
  rw [Heat.H, scaledEntropy_eq (sqrt_pos.mpr ht), he, mul_add, doubled_entropy_zero,
    log_mul (by positivity) (exp_pos _).ne', log_exp, log_sqrt ht.le]
  simp only [Space, finrank_euclideanSpace_fin]
  ring

variable (p : Law ι) (X : ι → Space n)

private theorem H_split {t : ℝ} (ht : 0 < t)
    (hz : ∀ i k, k ∉ E → ⟪e k, X i⟫ = 0) :
    Heat.H p X t = Eᶜ.card * log t + Heat.H p (fun i => read e E h (X i)) t := by
  let k := Fintype.card (↥(Eᶜ : Finset (Fin n)))
  have hi : inactive (splitMap e E h) ∘ X = (0 : ι → Space k) := by
    funext i
    change FrameLabel.project e Eᶜ (X i) = 0
    ext a
    exact hz i _ (mem_compl.mp ((Fintype.equivFin (↥(Eᶜ : Finset (Fin n)))).symm a).property)
  have ha : active (splitMap e E h) ∘ X = fun i => read e E h (X i) := rfl
  have hs := scaledEntropy_split (splitMap e E h) (sqrt_pos.mpr ht) p X
  let := sideLaw_probability (sqrt_pos.mpr ht) p (0 : ι → Space k)
  simp only [hi, ha, side_zero, integral_const, probReal_univ, one_smul] at hs
  have hd : (n : ℝ) = k + (m : ℝ) := by exact_mod_cast (dims E h).symm
  have hc : Eᶜ.card = k := (Fintype.card_coe _).symm
  rw [hc, ← H_zero p ht]
  unfold Heat.H
  rw [hs]
  simp only [Space, finrank_euclideanSpace_fin]
  rw [hd]
  ring


private theorem cross_split (Q : Fin n → ℝ) (q : ℝ)
    (hQ : ∀ l, Q l = if l ∈ E then q else 0) {t : ℝ} (ht : 0 < t)
    (hz : ∀ i k, k ∉ E → ⟪e k, X i⟫ = 0) :
    (∑ l, (log (Q l + t) + (HeatBlocks.energy e p X l + t)/(Q l + t) - 1)) =
      (∑ l, (log (q + t) + (HeatBlocks.energy (EuclideanSpace.basisFun (Fin m) ℝ)
        p (fun i => read e E h (X i)) l + t)/(q + t) - 1)) + (Eᶜ : Finset _).card * log t := by
  let f (l : Fin n) := log (Q l + t) + (HeatBlocks.energy e p X l + t)/(Q l + t) - 1
  rw [← sum_add_sum_compl E]
  congr 1
  · refine (E.sum_attach f).symm.trans ?_
    refine (Equiv.sum_comp h (fun i : E => f i.val)).symm.trans ?_
    refine sum_congr rfl fun l _ => ?_
    have hread (i : ι) : ⟪EuclideanSpace.basisFun (Fin m) ℝ l, read e E h (X i)⟫ =
        ⟪e (h l).val, X i⟫ := by
      rw [← OrthonormalBasis.repr_apply_apply]
      rfl
    simp only [f, hQ, (h l).property, ↓reduceIte, HeatBlocks.energy, hread]
  · have hc (l : Fin n) (hl : l ∈ Eᶜ) : f l = log t := by
      have hh := mem_compl.mp hl
      simp only [f, hQ, ite_eq_right hh, HeatBlocks.energy, hz _ _ hh, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sum_const_zero, zero_add, div_self ht.ne',
        add_sub_cancel_right]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]

theorem D_read (Q : Fin n → ℝ) (q : ℝ)
    (hQ : ∀ l, Q l = if l ∈ E then q else 0) {t : ℝ} (ht : 0 < t)
    (hz : ∀ i k, k ∉ E → ⟪e k, X i⟫ = 0) :
    HeatBlocks.D e p X Q (fun _ => t) =
      Heat.D p (fun i => read e E h (X i)) t (q+t) := by
  rw [← HeatBlocks.D_isotropic (EuclideanSpace.basisFun (Fin m) ℝ)
    p (fun i => read e E h (X i)) q ht, HeatBlocks.D, HeatBlocks.D,
    HeatBlocks.H_isotropic _ _ _ ht, HeatBlocks.H_isotropic _ _ _ ht,
    H_split e E h p X ht hz, cross_split e E h p X Q q hQ ht hz]
  ring

theorem D_mask (Q : Fin n → ℝ) (q : ℝ)
    (hQ : ∀ l, Q l = if l ∈ E then q else 0) {t : ℝ} (ht : 0 < t) :
    HeatBlocks.D e p (center p (fun i =>
      FineRotation.diag e (fun l => if l ∈ E then 1 else 0) (X i))) Q (fun _ => t) =
      Heat.D p (center p (fun i => read e E h (X i))) t (q+t) := by
  let L := FineRotation.diag e (fun l => if l ∈ E then 1 else 0)
  have he : center p (fun i => L (X i)) = fun i => L (center p X i) := by
    funext i
    simp only [center, map_sub, map_sum, map_smul]
  have hr : (fun i => read e E h (L (center p X i))) = center p (fun i => read e E h (X i)) := by
    have hu (z : Space n) : read e E h (L z) = read e E h z := by
      ext l
      change ⟪e (h l).val, L z⟫ = ⟪e (h l).val, z⟫
      unfold L
      rw [FineRotation.diag_inner, ite_eq_left (h l).property, one_mul]
    funext i
    simp only [hu, center, map_sub, map_sum, map_smul]
  have hz (i : ι) (k : Fin n) (hk : k ∉ E) : ⟪e k, L (center p X i)⟫ = 0 := by
    unfold L
    rw [FineRotation.diag_inner, ite_eq_right hk, zero_mul]
  rw [he, D_read e E h p _ Q q hQ ht hz, hr]

end Split

section Frame

open FrameLabel Comparison Frames

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (x : Word n) (v : Reference)

local notation "M" => Fintype.card (AngleTerminal.indices d w)
local notation "N" => Fintype.card (parts d w j)
local notation "S" => FrameCleanRef.shared d w j

private def inclusion (i : AngleTerminal.indices d w) : parts d w j :=
  ⟨i.val, mem_filter.mpr ⟨mem_univ _, by
    have hi := (mem_filter.mp i.property).2
    rw [hi]
    cases j <;> rfl⟩⟩

private def slot (i : Fin M) : S :=
  ⟨Fintype.equivFin (parts d w j)
    (inclusion d w j ((Fintype.equivFin (AngleTerminal.indices d w)).symm i)),
    mem_filter.mpr ⟨mem_univ _, by
      rw [Equiv.symm_apply_apply]
      exact (mem_filter.mp ((Fintype.equivFin (AngleTerminal.indices d w)).symm i).property).2⟩⟩

def order : Fin M ≃ ↥S :=
  Equiv.ofBijective (slot d w j) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b hab
      have hh := (Fintype.equivFin (parts d w j)).injective (congrArg Subtype.val hab)
      exact (Fintype.equivFin (AngleTerminal.indices d w)).symm.injective
        (Subtype.ext (congrArg (fun z : parts d w j => z.val) hh))
    · rw [Fintype.card_fin, Fintype.card_coe (FrameCleanRef.shared d w j),
        FrameCleanRef.shared_card, AngleTerminal.shared_card])

def project : Space N →ₗ[ℝ] Space M :=
  read (EuclideanSpace.basisFun (Fin N) ℝ) S (order d w j)

theorem project_std : MeasurePreserving (project d w j)
    (stdGaussian (Space N)) (stdGaussian (Space M)) := by
  let f : Fin M ↪ Fin N :=
    ⟨fun i => (order d w j i).val, Subtype.val_injective.comp (order d w j).injective⟩
  have he : ⇑(project d w j) = AngleBridge.select f := by
    ext z i
    change ⟪EuclideanSpace.basisFun (Fin N) ℝ (f i), z⟫ = z (f i)
    rw [← OrthonormalBasis.repr_apply_apply]
    rfl
  rw [he]
  exact AngleBridge.select_normal f

theorem project_part (z : Space n) :
    project d w j ((design d w j x v).part z) =
      toLp 2 (fun i => ⟪AngleTerminal.shared d w j i, z⟫) := by
  ext i
  change ⟪(design d w j x v).basis (order d w j i).val, (design d w j x v).part z⟫ =
    ⟪AngleTerminal.shared d w j i, z⟫
  rw [FrameCleanRef.coordinate]
  let a := (Fintype.equivFin (AngleTerminal.indices d w)).symm i
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin (parts d w j)).symm
    (Fintype.equivFin (parts d w j) (inclusion d w j a))).val, z⟫ =
    ⟪AngleTerminal.sharedAxis d w j a.val, z⟫
  rw [Equiv.symm_apply_apply]
  have hi := (mem_filter.mp a.property).2
  have hv := common_axis d w a.val (by rw [hi])
  cases j
  · rw [FrameCleanRef.direct_false]
    exact congrArg (fun u => ⟪u, z⟫) hv.symm
  · exact congrArg (fun u => ⟪u, z⟫) hv

local notation "B" => EuclideanSpace.basisFun (Fin N) ℝ

private theorem ref (l : Fin N) :
    (design d w j x v).Q l = if l ∈ S then v.g * v.r else 0 := by
  simp only [design, FrameCleanRef.shared, Finset.mem_filter, Finset.mem_univ, true_and]

theorem D_project {ι : Type} [Fintype ι] (p : Law ι) (V : ι → Space N)
    {t : ℝ} (ht : 0 < t) :
    HeatBlocks.D B p (center p (fun i =>
      FineRotation.diag B (fun l => if l ∈ S then 1 else 0) (V i)))
      (design d w j x v).Q (fun _ => t) =
      Heat.D p (center p (fun i => project d w j (V i))) t (v.g * v.r + t) :=
  D_mask B S (order d w j) p V (design d w j x v).Q (v.g * v.r) (ref d w j x v) ht

end Frame

end Six.ResidualProject
