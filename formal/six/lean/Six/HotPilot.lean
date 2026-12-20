import Six.PilotSeed
import Six.LowAxes

/-!
# The pilot and the original residual signal

Drawing a tag and then its posterior symbol gives the same observation
as drawing the transmitted index and adding independent pilot noise.
The pilot noise can be split into complementary blocks before drawing
any further observations.
-/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Channel Letters.Channel.GaussianInputs Comparison
open MeasureTheory ProbabilityTheory Real
open scoped ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)

local notation "K" => Space d.dimK
local notation "V" => Space d.dimV

def hotJoint : Measure (Tag x d × Fin d.count) :=
  (law x k d ⊗ₘ weights x k d s h) ⊗ₘ postKernel x k d s h

instance hotJoint_probability : IsProbabilityMeasure (hotJoint x k d s h) := by
  unfold hotJoint
  infer_instance

/-- After forgetting the label, the pilot and symbol have the original
joint law. The pilot is in physical units. -/
theorem hot_pilot (hθ : 0 < k.θ) :
    (hotJoint x k d s h).map (fun z => (√k.θ • z.1.1, d.symbol z.2)) =
      (x.p.dist.prod (normal d.dimK k.θ)).map
        (fun z => (d.pilot (x.X z.1) + z.2, d.part (x.X z.1))) := by
  obtain ⟨D,hD,he⟩ := PilotSeed.exists_draw s h.measurable_weight h.measurable_post
  let Y (z : x.I × K × unitInterval) := (√k.θ)⁻¹ • d.pilot (x.X z.1) + z.2.1
  let L (z : x.I × K × unitInterval) := ((Y z,D (z.1,Y z,z.2.2)),d.code z.1)
  have hY : Measurable Y :=
    (((measurable_of_finite (fun i => d.pilot (x.X i))).comp measurable_fst).const_smul
      (√k.θ)⁻¹).add measurable_snd.fst
  have hL : Measurable L :=
    (hY.prodMk (hD.comp (measurable_fst.prodMk (hY.prodMk measurable_snd.snd)))).prodMk
      ((measurable_of_finite d.code).comp measurable_fst)
  change (x.p.dist.prod ((stdGaussian K).prod volume)).map L = hotJoint x k d s h at he
  have hs : MeasurePreserving (fun z : K => √k.θ • z) (stdGaussian K) (normal d.dimK k.θ) :=
    ⟨measurable_id.const_smul (√k.θ),rfl⟩
  have hn : MeasurePreserving Prod.fst ((stdGaussian K).prod (volume : Measure unitInterval))
      (stdGaussian K) := measurePreserving_fst
  have hh := (MeasurePreserving.id x.p.dist).prod (hs.comp hn)
  have hf : Measurable (fun z : Tag x d × Fin d.count => (√k.θ • z.1.1, d.symbol z.2)) :=
    (measurable_fst.fst.const_smul (√k.θ)).prodMk ((measurable_of_finite d.symbol).comp measurable_snd)
  have hg : Measurable (fun z : x.I × K => (d.pilot (x.X z.1) + z.2, d.part (x.X z.1))) :=
    (((measurable_of_finite (fun i => d.pilot (x.X i))).comp measurable_fst).add
      measurable_snd).prodMk ((measurable_of_finite (fun i => d.part (x.X i))).comp measurable_fst)
  rw [← he, Measure.map_map hf hL, ← hh.map_eq, Measure.map_map hg hh.measurable]
  congr 1
  funext z
  change (√k.θ • Y z, d.symbol (d.code z.1)) =
    (d.pilot (x.X z.1) + √k.θ • z.2.1, d.part (x.X z.1))
  simp only [Y, smul_add, smul_inv_smul₀ (sqrt_pos.mpr hθ).ne', d.signal]

/-- The selected pilot block is last. Its Gaussian noise is independent
of both the complementary noise and the transmitted index. -/
theorem hot_split {a b : ℕ} (F : K ≃ᵐ Space a × Space b)
    (hF : MeasurePreserving F (normal d.dimK k.θ) ((normal a k.θ).prod (normal b k.θ)))
    (hAdd : ∀ z w, F (z+w) = F z + F w) (hθ : 0 < k.θ) :
    (hotJoint x k d s h).map (fun z =>
      (((F (√k.θ • z.1.1)).1,d.symbol z.2),(F (√k.θ • z.1.1)).2)) =
      (x.p.dist.prod ((normal a k.θ).prod (normal b k.θ))).map (fun z =>
        (((F (d.pilot (x.X z.1))).1 + z.2.1,d.part (x.X z.1)),
          (F (d.pilot (x.X z.1))).2 + z.2.2)) := by
  let f (z : K × V) := (((F z.1).1,z.2),(F z.1).2)
  have hf : Measurable f :=
    (((F.measurable.comp measurable_fst).fst.prodMk measurable_snd).prodMk
      (F.measurable.comp measurable_fst).snd)
  have hp : Measurable (fun z : Tag x d × Fin d.count => (√k.θ • z.1.1, d.symbol z.2)) :=
    (measurable_fst.fst.const_smul (√k.θ)).prodMk ((measurable_of_finite d.symbol).comp measurable_snd)
  have hg : Measurable (fun z : x.I × K => (d.pilot (x.X z.1) + z.2, d.part (x.X z.1))) :=
    (((measurable_of_finite (fun i => d.pilot (x.X i))).comp measurable_fst).add
      measurable_snd).prodMk ((measurable_of_finite (fun i => d.part (x.X i))).comp measurable_fst)
  have he := congrArg (Measure.map f) (hot_pilot x k d s h hθ)
  rw [Measure.map_map hf hp, Measure.map_map hf hg] at he
  refine he.trans ?_
  have hM := (MeasurePreserving.id x.p.dist).prod hF
  have hX : Measurable (fun z : x.I × Space a × Space b => F (d.pilot (x.X z.1))) :=
    (measurable_of_finite (fun i => F (d.pilot (x.X i)))).comp measurable_fst
  have hV : Measurable (fun z : x.I × Space a × Space b => d.part (x.X z.1)) :=
    (measurable_of_finite (fun i => d.part (x.X i))).comp measurable_fst
  erw [← hM.map_eq, Measure.map_map (((hX.fst.add measurable_snd.fst).prodMk hV).prodMk
    (hX.snd.add measurable_snd.snd)) hM.measurable]
  congr 1
  funext z
  change (((F (d.pilot (x.X z.1) + z.2)).1,d.part (x.X z.1)),
    (F (d.pilot (x.X z.1) + z.2)).2) = _
  rw [hAdd]
  rfl

section Selected

variable (A : Finset (Fin d.dimK))

local notation "B" => EuclideanSpace.basisFun (Fin d.dimK) ℝ
local notation "F" => LowAxes.split B A
local notation "a" => Fintype.card (Aᶜ : Finset (Fin d.dimK))
local notation "b" => Fintype.card A

theorem hot_normal (t : ℝ) :
    MeasurePreserving F (normal d.dimK t) ((normal a t).prod (normal b t)) := by
  have he : HeatBlocks.gaussian B (fun _ => t) = normal d.dimK t := by
    rw [HeatBlocks.gaussian, normal]
    congr 1
    funext z
    exact FineRotation.diag_const _ _ _
  refine ⟨(F).measurable, ?_⟩
  rw [← he, LowAxes.factor, LowAxes.block_normal _ _ (q := t) (fun _ _ => rfl),
    LowAxes.block_normal _ _ (q := t) (fun _ _ => rfl)]

theorem hot_project (hθ : 0 < k.θ) :
    (hotJoint x k d s h).map (fun z =>
      (((F (√k.θ • z.1.1)).1,d.symbol z.2),(F (√k.θ • z.1.1)).2)) =
      (x.p.dist.prod ((normal a k.θ).prod (normal b k.θ))).map (fun z =>
        (((F (d.pilot (x.X z.1))).1 + z.2.1,d.part (x.X z.1)),
          (F (d.pilot (x.X z.1))).2 + z.2.2)) :=
  hot_split x k d s h F (hot_normal x d A k.θ) (LowAxes.split_add B A) hθ

end Selected

end Six.PilotCharge
