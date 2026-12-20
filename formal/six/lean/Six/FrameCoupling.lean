import Six.FrameLabel
import Six.FrameObservation

/-!
# Pilot noise in the two frames

Keep the own-frame high noise, fill the other coordinates independently,
then express the resulting vector in the direct frame. The random seed
for the label is independent of this entire vector.
-/

noncomputable section
namespace Six.FrameCoupling

open MeasureTheory ProbabilityTheory Letters.Channel AngleGeometry AngleBridge
open Frames Comparison Real
open scoped RealInnerProductSpace Classical

section Fill

variable {ι κ : Type}

def pick (f : ι ↪ κ) : κ ↪ ι ⊕ κ where
  toFun := Function.extend f Sum.inl Sum.inr
  inj' := by
    apply Function.LeftInverse.injective (g := Sum.elim (⇑f) id)
    intro k
    by_cases h : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := h
      rw [f.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      rfl

variable [Fintype ι] [Fintype κ]

def join (z : V ι × V κ) : V (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (⇑z.1) (⇑z.2))

theorem join_law : MeasurePreserving (join (ι := ι) (κ := κ))
    ((stdGaussian (V ι)).prod (stdGaussian (V κ))) (stdGaussian (V (ι ⊕ κ))) := by
  have h (I : Type) [Fintype I] : MeasurePreserving (@WithLp.toLp 2 (I → ℝ))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) (stdGaussian (V I)) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hh (I : Type) [Fintype I] : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (stdGaussian (V I)) (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    (h I).symm (MeasurableEquiv.toLp 2 _)
  have he := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : ι ⊕ κ => ℝ) (fun _ => gaussianReal 0 1)
  exact (h (ι ⊕ κ)).comp (he.comp ((hh ι).prod (hh κ)))

def fill (f : ι ↪ κ) (z : V ι × V κ) := select (pick f) (join z)

theorem fill_law (f : ι ↪ κ) : MeasurePreserving (fill f)
    ((stdGaussian (V ι)).prod (stdGaussian (V κ))) (stdGaussian (V κ)) :=
  (select_normal (pick f)).comp join_law

theorem fill_apply (f : ι ↪ κ) (z : V ι × V κ) (i : ι) : fill f z (f i) = z.1 i := by
  change join z (Function.extend f Sum.inl Sum.inr (f i)) = _
  rw [f.injective.extend_apply]
  rfl

variable {n : ℕ}

theorem project_law (e : OrthonormalBasis κ ℝ (Space n)) (S : Finset κ) :
    MeasurePreserving (FrameLabel.project e S)
      (stdGaussian (Space n)) (stdGaussian (Space (Fintype.card S))) := by
  let f : Fin (Fintype.card S) ↪ κ :=
    ⟨fun i => ((Fintype.equivFin S).symm i).val,
      Subtype.val_injective.comp (Fintype.equivFin S).symm.injective⟩
  have hm : MeasurePreserving e.repr (stdGaussian (Space n)) (stdGaussian (V κ)) :=
    ⟨e.repr.continuous.measurable, stdGaussian_map e.repr⟩
  have he : ⇑(FrameLabel.project e S) = select f ∘ e.repr := by
    ext z i
    exact (e.repr_apply_apply z (f i)).symm
  rw [he]
  exact (select_normal f).comp hm

end Fill

section Frames
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)

def start : active d w j ↪ d.Index where
  toFun i := ⟨i.val, ⟨0, i.val.val.dim_pos⟩⟩
  inj' _ _ h := Subtype.ext (congrArg Sigma.fst h)

def physical (z : V (active d w j) × V d.Index) : Space n :=
  (d.basis (fun _ => j)).repr.symm (fill (start d w j) z)

theorem physical_law : MeasurePreserving (physical d w j)
    ((stdGaussian (V (active d w j))).prod (stdGaussian (V d.Index))) (stdGaussian (Space n)) := by
  let e := (d.basis (fun _ => j)).repr.symm
  have hm : MeasurePreserving e (stdGaussian (V d.Index)) (stdGaussian (Space n)) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  exact hm.comp (fill_law (start d w j))

theorem physical_high (z : V (active d w j) × V d.Index) (i : active d w j) :
    ⟪FrameBridge.highAxis d w j i, physical d w j z⟫ = z.1 i := by
  have he : FrameBridge.highAxis d w j i = (d.basis (fun _ => j)) (start d w j i) :=
    (d.basis_apply (fun _ => j) i.val ⟨0, i.val.val.dim_pos⟩).symm
  rw [he, ← OrthonormalBasis.repr_apply_apply, physical, LinearIsometryEquiv.apply_symm_apply]
  exact fill_apply (start d w j) z i

end Frames

section Disclosure

open FrameLabel
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (x : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (k : Constants) (v : Reference)
    {U Seed : Type} [MeasurableSpace U] [MeasurableSpace Seed]
    (seed : Measure Seed) [IsProbabilityMeasure seed]

/-- Rotate to the other sender's basis and retain its low coordinates. -/
def directNoise (z : V (active d w j) × V d.Index) :=
  (design d w j x v).pilot (physical d w j z)

theorem direct_law : MeasurePreserving (directNoise x d w j v)
    ((stdGaussian (V (active d w j))).prod (stdGaussian (V d.Index)))
    (stdGaussian (Space (design d w j x v).dimK)) :=
  (project_law (FrameLabel.direct d w j) (parts d w j)ᶜ).comp (physical_law d w j)

abbrev Input (I : Type) := (x.I × V (active d w j)) × V d.Index × I

def rotate (z : Input x d w j Seed) :=
  (z.1.1, directNoise x d w j v (z.1.2,z.2.1), z.2.2)

theorem rotate_law : MeasurePreserving (rotate x d w j v (Seed := Seed))
    ((x.p.dist.prod (stdGaussian (V (active d w j)))).prod
      ((stdGaussian (V d.Index)).prod seed))
    (x.p.dist.prod ((stdGaussian (Space (design d w j x v).dimK)).prod seed)) := by
  let A := stdGaussian (V (active d w j))
  let B := stdGaussian (V d.Index)
  have he := ((direct_law x d w j v).prod (MeasurePreserving.id seed)).comp
    ((measurePreserving_prodAssoc A B seed).symm MeasurableEquiv.prodAssoc)
  exact ((MeasurePreserving.id x.p.dist).prod he).comp
    (measurePreserving_prodAssoc x.p.dist A (B.prod seed))

/-- The direct reading and the own-frame high observation use the same
physical noise. The label also has an independent random seed. -/
theorem disclosure_coupled
    (D : x.I × Space (design d w j x v).dimK × Seed → U) (hD : Measurable D) :
    let F := design d w j x v
    ∃ (l : FrameBridge.Disclosure x d w j) (K : l.experiment.Ω → Space F.dimK)
        (N : l.experiment.Ω → U), Measurable K ∧ Measurable N ∧
      l.experiment.law.map (fun ω => (l.experiment.msg ω, K ω, N ω)) =
        (x.p.dist.prod ((stdGaussian (Space F.dimK)).prod seed)).map (fun z =>
          let y := (√k.θ)⁻¹ • F.pilot (x.X z.1) + z.2.1
          (z.1, y, D (z.1, y, z.2.2))) ∧
      l.experiment.labels = MeasurableSpace.comap (fun ω => (K ω,N ω)) inferInstance ∧
      ∃ (Z : l.experiment.Ω → Space n) (R : l.experiment.Ω → Seed),
        MeasurePreserving (fun ω => (l.experiment.msg ω, Z ω, R ω)) l.experiment.law
          (x.p.dist.prod ((stdGaussian (Space n)).prod seed)) ∧
        (∀ ω i, ⟪FrameBridge.highAxis d w j i, Z ω⟫ = l.experiment.noise ω i) ∧
        (∀ ω, K ω = (√k.θ)⁻¹ • F.pilot (x.X (l.experiment.msg ω)) + F.pilot (Z ω)) ∧
        (∀ ω, N ω = D (l.experiment.msg ω, K ω, R ω)) := by
  let F := design d w j x v
  let read (z : x.I × Space F.dimK × Seed) :=
    (√k.θ)⁻¹ • F.pilot (x.X z.1) + z.2.1
  have hr : Measurable read :=
    (((measurable_of_finite (fun i => F.pilot (x.X i))).comp measurable_fst).const_smul
      (√k.θ)⁻¹).add (measurable_fst.comp measurable_snd)
  let draw (z : x.I × Space F.dimK × Seed) := D (z.1, read z, z.2.2)
  have hd : Measurable draw :=
    hD.comp (measurable_fst.prodMk (hr.prodMk (measurable_snd.comp measurable_snd)))
  have ht := rotate_law x d w j v seed
  let K := read ∘ rotate x d w j v (Seed := Seed)
  let N := draw ∘ rotate x d w j v (Seed := Seed)
  have hK : Measurable K := hr.comp ht.measurable
  have hN : Measurable N := hd.comp ht.measurable
  let l : FrameBridge.Disclosure x d w j :=
    { U := V d.Index × Seed
      L := Space F.dimK × U
      seed := (stdGaussian (V d.Index)).prod seed
      read := fun z => (K z, N z)
      measurable := hK.prodMk hN }
  let Z (z : Input x d w j Seed) := physical d w j (z.1.2,z.2.1)
  let R (z : Input x d w j Seed) := z.2.2
  have he := ((physical_law d w j).prod (MeasurePreserving.id seed)).comp
    ((measurePreserving_prodAssoc (stdGaussian (V (active d w j))) (stdGaussian (V d.Index))
      seed).symm MeasurableEquiv.prodAssoc)
  have hz := ((MeasurePreserving.id x.p.dist).prod he).comp
    (measurePreserving_prodAssoc x.p.dist (stdGaussian (V (active d w j)))
      ((stdGaussian (V d.Index)).prod seed))
  refine ⟨l,K,N,hK,hN,?_,rfl,Z,R,hz,fun z i => physical_high d w j (z.1.2,z.2.1) i,
    fun _ => rfl,fun _ => rfl⟩
  have h := congrArg (Measure.map (fun z => (z.1, read z, draw z))) ht.map_eq
  rw [Measure.map_map (measurable_fst.prodMk (hr.prodMk hd)) ht.measurable] at h
  exact h

/-- Forgetting the underlying Gaussian leaves the ordinary joint pilot law. -/
theorem disclosure
    (D : x.I × Space (design d w j x v).dimK × Seed → U) (hD : Measurable D) :
    let F := design d w j x v
    ∃ (l : FrameBridge.Disclosure x d w j) (K : l.experiment.Ω → Space F.dimK)
        (N : l.experiment.Ω → U), Measurable K ∧ Measurable N ∧
      l.experiment.law.map (fun ω => (l.experiment.msg ω, K ω, N ω)) =
        (x.p.dist.prod ((stdGaussian (Space F.dimK)).prod seed)).map (fun z =>
          let y := (√k.θ)⁻¹ • F.pilot (x.X z.1) + z.2.1
          (z.1, y, D (z.1, y, z.2.2))) ∧
      l.experiment.labels = MeasurableSpace.comap (fun ω => (K ω,N ω)) inferInstance := by
  obtain ⟨l,K,N,hK,hN,h,hL,_⟩ := disclosure_coupled x d w j k v seed D hD
  exact ⟨l,K,N,hK,hN,h,hL⟩

/-- The same joint distribution with the latent symbol encoded and
the observed pilot-label pair placed first. -/
theorem disclosure_code
    (D : x.I × Space (design d w j x v).dimK × Seed → U) (hD : Measurable D) :
    let F := design d w j x v
    ∃ (l : FrameBridge.Disclosure x d w j) (K : l.experiment.Ω → Space F.dimK)
        (N : l.experiment.Ω → U), Measurable K ∧ Measurable N ∧
      l.experiment.law.map (fun ω => ((K ω, N ω), F.code (l.experiment.msg ω))) =
        (x.p.dist.prod ((stdGaussian (Space F.dimK)).prod seed)).map (fun z =>
          let y := (√k.θ)⁻¹ • F.pilot (x.X z.1) + z.2.1
          ((y, D (z.1, y, z.2.2)), F.code z.1)) ∧
      l.experiment.labels = MeasurableSpace.comap (fun ω => (K ω,N ω)) inferInstance := by
  let F := design d w j x v
  obtain ⟨l,K,N,hK,hN,h,hL⟩ := disclosure x d w j k v seed D hD
  refine ⟨l,K,N,hK,hN,?_,hL⟩
  let f (z : x.I × Space F.dimK × U) := (z.2, F.code z.1)
  have hf : Measurable f :=
    measurable_snd.prodMk ((measurable_of_finite F.code).comp measurable_fst)
  have h' := congrArg (Measure.map f) h
  have hp := measurable_of_finite (fun i => (design d w j x v).pilot (x.X i))
  have hm := l.experiment.msg_meas
  rw [Measure.map_map hf (hm.prodMk (hK.prodMk hN)),
    Measure.map_map hf (by fun_prop)] at h'
  exact h'

end Disclosure
end Six.FrameCoupling
