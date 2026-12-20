import Six.LowConditional

/-! Separate the side observation into the remaining pilot coordinates
and the entire second block. The order of the selected low coordinates
is identical to that of the original observation. -/

noncomputable section
namespace Six.HotAxes

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory WithLp
open PilotCharge FrameLabel Real Finset
open scoped RealInnerProductSpace

section Permutation

variable {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)

private def perm : Space c ≃ₗᵢ[ℝ] WithLp 2 (Space a × Space b) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin a ⊕ Fin b => ℝ))

private def reassemble : Space c ≃ᵐ Space a × Space b :=
  (perm e).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

private theorem reassemble_add (x y : Space c) :
    reassemble e (x+y) = reassemble e x + reassemble e y := by
  change ((perm e) (x+y)).ofLp = ((perm e) x).ofLp + ((perm e) y).ofLp
  rw [map_add]
  rfl

private theorem reassemble_standard :
    MeasurePreserving (reassemble e) (stdGaussian (Space c))
      ((stdGaussian (Space a)).prod (stdGaussian (Space b))) := by
  refine ⟨(reassemble e).measurable, ?_⟩
  apply charFun_eq_prod_iff.mp
  intro t
  have hm : Measurable (toLp 2 : Space a × Space b → WithLp 2 (Space a × Space b)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [Measure.map_map hm (reassemble e).measurable]
  change charFun ((stdGaussian (Space c)).map (perm e)) t = _
  rw [stdGaussian_map,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,
    ← Complex.exp_add]
  have he := congrArg (fun r : ℝ => (r : ℂ)) (prod_norm_sq_eq_of_L2 t)
  simp only [WithLp.fst, WithLp.snd] at he
  push_cast at he
  congr 1
  linear_combination -he / 2

private theorem reassemble_normal (t : ℝ) :
    MeasurePreserving (reassemble e) (normal c t) ((normal a t).prod (normal b t)) := by
  have hm (n : ℕ) : Measurable (fun z : Space n => √t • z) :=
    measurable_id.const_smul (√t)
  refine ⟨(reassemble e).measurable, ?_⟩
  rw [normal,normal,normal,Measure.map_map (reassemble e).measurable (hm c),
    Measure.map_prod_map _ _ (hm a) (hm b),← (reassemble_standard e).map_eq,
    Measure.map_map ((hm a).prodMap (hm b)) (reassemble e).measurable]
  congr 1

end Permutation

variable {n : ℕ} (x : Word n) (d : Design x)
    (A : Finset (Fin d.dimK ⊕ Fin d.dimV)) (hA : ∀ i, Sum.inr i ∉ A)

def highSet := univ.filter (fun i : Fin d.dimK => Sum.inl i ∉ A)

local notation "H" => highSet x d A
local notation "L" => Fintype.card A
local notation "U" => Fintype.card (Aᶜ : Finset (Fin d.dimK ⊕ Fin d.dimV))
local notation "M" => Fintype.card (H)

private def lowEquiv (hA : ∀ i, Sum.inr i ∉ A) :
    {i : Fin d.dimK // Sum.inl i ∈ A} ≃ ↥A :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i.val,i.property⟩) (by
    constructor
    · exact fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
    · rintro ⟨i|i,h⟩
      · exact ⟨⟨i,h⟩,rfl⟩
      · exact False.elim (hA i h))

private def highEquiv : ↥(H) ≃ {i : Fin d.dimK // Sum.inl i ∉ A} where
  toFun i := ⟨i.val,(mem_filter.mp i.property).2⟩
  invFun i := ⟨i.val,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pilotIndex (hA : ∀ i, Sum.inr i ∉ A) :
    Fin (M) ⊕ Fin (L) ≃ Fin d.dimK :=
  (Equiv.sumComm _ _).trans (((((Fintype.equivFin A).symm.trans
    (lowEquiv x d A hA).symm).sumCongr ((Fintype.equivFin (H)).symm.trans
      (highEquiv x d A)))).trans (Equiv.sumCompl (fun i => Sum.inl i ∈ A)))

def pilotSplit (hA : ∀ i, Sum.inr i ∉ A) : Space d.dimK ≃ᵐ Space (M) × Space (L) :=
  reassemble (pilotIndex x d A hA)

theorem pilot_add (z w : Space d.dimK) :
    pilotSplit x d A hA (z+w) = pilotSplit x d A hA z + pilotSplit x d A hA w :=
  reassemble_add _ _ _

theorem pilot_normal (t : ℝ) :
    MeasurePreserving (pilotSplit x d A hA) (normal d.dimK t)
      ((normal (M) t).prod (normal (L) t)) :=
  reassemble_normal _ _

private def restEquiv (hA : ∀ i, Sum.inr i ∉ A) :
    ↥(H) ⊕ Fin d.dimV ≃ ↥(Aᶜ : Finset (Fin d.dimK ⊕ Fin d.dimV)) :=
  Equiv.ofBijective (Sum.elim
    (fun i => ⟨Sum.inl i.val,mem_compl.mpr (mem_filter.mp i.property).2⟩)
    (fun i => ⟨Sum.inr i,mem_compl.mpr (hA i)⟩)) (by
      constructor
      · rintro (i|i) (j|j) he
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)))
        · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val he))
        · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val he.symm))
        · exact congrArg Sum.inr (Sum.inr.inj (congrArg Subtype.val he))
      · rintro ⟨i|i,h⟩
        · exact ⟨.inl ⟨i,mem_filter.mpr ⟨mem_univ _,mem_compl.mp h⟩⟩,rfl⟩
        · exact ⟨.inr i,rfl⟩)

private def sideIndex (hA : ∀ i, Sum.inr i ∉ A) :
    Fin (M) ⊕ Fin d.dimV ≃ Fin (U) :=
  (((Fintype.equivFin (H)).symm.sumCongr (Equiv.refl _)).trans
    (restEquiv x d A hA)).trans (Fintype.equivFin _)

def sideSplit (hA : ∀ i, Sum.inr i ∉ A) : Space (U) ≃ᵐ Space (M) × Space d.dimV :=
  reassemble (sideIndex x d A hA)

theorem side_add (z w : Space (U)) :
    sideSplit x d A hA (z+w) = sideSplit x d A hA z + sideSplit x d A hA w :=
  reassemble_add _ _ _

theorem side_normal (t : ℝ) :
    MeasurePreserving (sideSplit x d A hA) (normal (U) t)
      ((normal (M) t).prod (normal d.dimV t)) :=
  reassemble_normal _ _

local notation "axes" => terminalAxes x d

theorem low_signal (z : Space n) :
    project axes A z = (pilotSplit x d A hA (d.pilot z)).2 := by
  ext i
  let l := (Fintype.equivFin A).symm i
  let a := (lowEquiv x d A hA).symm l
  have he : l.val = Sum.inl a.val :=
    (congrArg Subtype.val ((lowEquiv x d A hA).apply_symm_apply l)).symm
  change ⟪(axes) l.val,z⟫ = d.pilot z a.val
  rw [he,terminalAxes_inl]

theorem side_signal (z : Space n) :
    sideSplit x d A hA (project axes Aᶜ z) =
      ((pilotSplit x d A hA (d.pilot z)).1,d.part z) := by
  let f := Fintype.equivFin (Aᶜ : Finset (Fin d.dimK ⊕ Fin d.dimV))
  have he (l : ↥(Aᶜ : Finset (Fin d.dimK ⊕ Fin d.dimV))) :
      project axes Aᶜ z (f l) = ⟪(axes) l.val,z⟫ := by
    change ⟪(axes) (f.symm (f l)).val,z⟫ = _
    rw [Equiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · ext i
    let l := (Fintype.equivFin (H)).symm i
    change project axes Aᶜ z (f (restEquiv x d A hA (.inl l))) = d.pilot z l.val
    rw [he]
    exact terminalAxes_inl x d z l.val
  · ext i
    change project axes Aᶜ z (f (restEquiv x d A hA (.inr i))) = d.part z i
    rw [he]
    exact terminalAxes_inr x d z i

variable (B t : ℝ)

/-- The same message drives the three readings. The two side noises
have heat B and the selected pilot noise has heat t. -/
def target (hA : ∀ i, Sum.inr i ∉ A) (B t : ℝ) :
    Measure ((Space (M) × Space d.dimV) × Space (L)) :=
  (x.p.dist.prod (((normal (M) B).prod (normal d.dimV B)).prod (normal (L) t))).map
    (fun z => (((pilotSplit x d A hA (d.pilot (x.X z.1))).1 + z.2.1.1,
      d.part (x.X z.1) + z.2.1.2),
      (pilotSplit x d A hA (d.pilot (x.X z.1))).2 + z.2.2))

private theorem target_meas :
    Measurable (fun z : x.I × (Space (M) × Space d.dimV) × Space (L) =>
      (((pilotSplit x d A hA (d.pilot (x.X z.1))).1 + z.2.1.1,
        d.part (x.X z.1) + z.2.1.2),
        (pilotSplit x d A hA (d.pilot (x.X z.1))).2 + z.2.2)) := by
  have hp := (measurable_of_finite (fun i => pilotSplit x d A hA (d.pilot (x.X i))))
  have hv := (measurable_of_finite (fun i => d.part (x.X i)))
  exact (((hp.fst.comp measurable_fst).add measurable_snd.fst.fst).prodMk
    ((hv.comp measurable_fst).add measurable_snd.fst.snd)).prodMk
      ((hp.snd.comp measurable_fst).add measurable_snd.snd)

instance target_probability : IsProbabilityMeasure (target x d A hA B t) :=
  (Measure.isProbabilityMeasure_map_iff (target_meas x d A hA).aemeasurable).mpr inferInstance


theorem joint_map :
    (LowConditional.joint (terminalAxes x d) x.p x.X A (fun i => if i ∈ A then t else B)).map (Prod.map (sideSplit x d A hA) id) = target x d A hA B t := by
  have hs : Measurable (fun z : x.I × Space (U) × Space (L) =>
      (project axes Aᶜ (x.X z.1) + z.2.1,project axes A (x.X z.1) + z.2.2)) :=
    (((measurable_of_finite (fun i => project axes Aᶜ (x.X i))).comp
      measurable_fst).add measurable_snd.fst).prodMk
      (((measurable_of_finite (fun i => project axes A (x.X i))).comp
        measurable_fst).add measurable_snd.snd)
  have hn := (MeasurePreserving.id x.p.dist).prod ((side_normal x d A hA B).prod
    (MeasurePreserving.id (normal (L) t)))
  rw [LowConditional.two_heats _ _ _ _ _ (u := B) (t := t)
    (fun _ hi => ite_eq_right (mem_compl.mp hi)) (fun _ hi => ite_eq_left hi),
    Measure.map_map ((sideSplit x d A hA).measurable.prodMap measurable_id) hs,
    target,← hn.map_eq,Measure.map_map (target_meas x d A hA) hn.measurable]
  congr 1
  funext z
  change (sideSplit x d A hA (project axes Aᶜ (x.X z.1) + z.2.1),
    project axes A (x.X z.1) + z.2.2) = _
  rw [side_add, side_signal, low_signal x d A hA]
  rfl

theorem side_info {a : ℕ} {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure (Y × Space a)) [IsProbabilityMeasure μ] (g : Y ≃ᵐ Z) :
    CostLow.info μ = CostLow.info (μ.map (Prod.map g id)) := by
  let f : Y × Space a ≃ᵐ Z × Space a := MeasurableEquiv.prodCongr g (MeasurableEquiv.refl _)
  have he : (μ.map (Prod.map g id)).fst = μ.fst.map g := by
    rw [Measure.fst, Measure.map_map measurable_fst (g.measurable.prodMap measurable_id),
      Measure.fst, Measure.map_map g.measurable measurable_fst]
    rfl
  have hs : (μ.map (Prod.map g id)).snd = μ.snd := by
    rw [Measure.snd,Measure.map_map measurable_snd (g.measurable.prodMap measurable_id)]
    rfl
  have hp := Measure.map_prod_map μ.fst μ.snd g.measurable measurable_id
  rw [Measure.map_id] at hp
  rw [CostLow.info,CostLow.info,he,hs,hp]
  exact Channel.kl_rearrange μ (μ.fst.prod μ.snd) f

theorem info_eq : CostLow.info (LowConditional.joint (terminalAxes x d) x.p x.X A (fun i => if i ∈ A then t else B)) = CostLow.info (target x d A hA B t) := by
  rw [side_info (LowConditional.joint (terminalAxes x d) x.p x.X A (fun i => if i ∈ A then t else B)) (sideSplit x d A hA),joint_map]

end Six.HotAxes
