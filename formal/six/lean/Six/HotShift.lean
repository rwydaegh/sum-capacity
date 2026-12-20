import Six.CostLow
import Six.NoisyDisclosure

/-!
# Changing the residual in the hot side observation

A kernel depending on the tag alone draws the other side coordinate,
the smoothed mean, and the low reading. It is shared by the true and
Gaussian residuals. After one more unit of heat on both side coordinates,
only the residual displacement enters the information bound.
-/

noncomputable section
namespace Six.HotShift

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
open GaussianInputs WithLp
open scoped ENNReal ProbabilityTheory

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω] {m n l : ℕ}

private def unwrap (m n : ℕ) :
    WithLp 2 (Space m × Space n) ≃L[ℝ] (Space m × Space n) :=
  (WithLp.linearEquiv 2 ℝ (Space m × Space n)).toContinuousLinearEquiv

private theorem unit_noise :
    HeatShift.noise (unwrap m n) = (normal m 1).prod (normal n 1) := by
  have hn (k : ℕ) : normal k 1 = stdGaussian (Space k) := by simp [normal]
  rw [hn, hn]
  apply charFun_eq_prod_iff.mp
  intro t
  have hm : Measurable (toLp 2 : (Space m × Space n) → WithLp 2 (Space m × Space n)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [HeatShift.noise, Measure.map_map hm (unwrap m n).continuous.measurable,
    show (toLp 2 ∘ ⇑(unwrap m n)) = id from rfl, Measure.map_id,
    charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  have he := congrArg (fun r : ℝ => (r : ℂ)) (prod_norm_sq_eq_of_L2 t)
  push_cast at he
  congr 1
  rw [he]
  change -((‖t.fst‖ : ℂ)^2 + (‖t.snd‖ : ℂ)^2) / 2 =
    -((‖t.fst‖ : ℂ)^2) / 2 + -((‖t.snd‖ : ℂ)^2) / 2
  ring

private theorem displacement (a : Space m) (b x y : Space n) :
    ‖(unwrap m n).symm ((a,b+x) - (a,b+y))‖^2 = ‖x - y‖^2 := by
  rw [prod_norm_sq_eq_of_L2]
  change ‖a-a‖^2 + ‖b+x-(b+y)‖^2 = _
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_sub_add_left_eq_sub]

/-- Add one unit of independent heat to the two side coordinates. -/
def fresh (μ : Measure ((Space m × Space n) × Space l)) :=
  (μ.prod ((normal m 1).prod (normal n 1))).map (fun z => (z.1.1 + z.2,z.1.2))

instance fresh_probability (μ : Measure ((Space m × Space n) × Space l))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (fresh μ) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd).aemeasurable).mpr
      inferInstance

private theorem fresh_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Space m × Space n} {Y : Ω → Space l} (hx : Measurable X) (hy : Measurable Y) :
    fresh (μ.map (fun w => (X w,Y w))) =
      HeatShift.observation μ X Y (HeatShift.noise (unwrap m n)) := by
  rw [unit_noise, fresh, NoisyDisclosure.append_map μ _
    (f := fun z => (z.1.1 + z.2,z.1.2)) (hx.prodMk hy)
    ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd)]
  rfl

private theorem compare_maps (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X X' : Ω → Space m × Space n} {Y : Ω → Space l}
    (hx : Measurable X) (hx' : Measurable X') (hy : Measurable Y)
    (hi : Integrable (fun w => ‖(unwrap m n).symm (X' w - X w)‖^2) μ) :
    let P := fresh (μ.map (fun w => (X' w,Y w)))
    let R := μ.map (fun w => (X w,Y w))
    P.snd = R.snd ∧ CostLow.info P ≤ CostLow.info R +
      ENNReal.ofReal ((∫ w, ‖(unwrap m n).symm (X' w - X w)‖^2 ∂μ) / 2) := by
  dsimp only
  rw [fresh_map μ hx' hy]
  constructor
  · rw [HeatShift.observation_snd μ hx' hy, Measure.snd_map_prodMk hx hy]
  · unfold CostLow.info
    rw [Measure.fst_map_prodMk hx hy, Measure.snd_map_prodMk hx hy]
    exact HeatShift.matrix_information μ (unwrap m n) hx hx' hy hi

/-- Draw the same additional experiment after either member of a
coupling, provided the kernel depends only on the common tag. -/
private theorem extend {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → B) (hf : Measurable f)
    (J : Kernel B C) [IsMarkovKernel J] :
    (μ ⊗ₘ J.comap f hf).map (Prod.map f id) = (μ.map f) ⊗ₘ J := by
  have hm := hf.prodMap (measurable_id (α := C))
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

variable (ρ : Measure (α × Space n)) [IsProbabilityMeasure ρ]
    (K : Kernel (α × Space n) (Space n)) [IsMarkovKernel K]
    (γ : Measure (Space n)) [IsProbabilityMeasure γ]
    (J : Kernel α (Space m × Space n × Space l)) [IsMarkovKernel J]

/-- The extra draw consists of the A reading, the label mean with
common smoothing noise, and the low reading, in that order. -/
def raw :=
  (ρ ⊗ₘ Kernel.prodMkRight (Space n) J).map (fun z => ((z.2.1,z.2.2.1 + z.1.2),z.2.2.2))

instance raw_probability : IsProbabilityMeasure (raw ρ J) :=
  (Measure.isProbabilityMeasure_map_iff ((measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.add measurable_fst.snd)).prodMk
      measurable_snd.snd.snd).aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure ρ] in
private theorem raw_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → α × Space n} (hf : Measurable f) (h : μ.map f = ρ) :
    (μ ⊗ₘ (Kernel.prodMkRight (Space n) J).comap f hf).map
      (fun z => ((z.2.1,z.2.2.1 + (f z.1).2),z.2.2.2)) = raw ρ J := by
  rw [raw, ← h, ← extend μ f hf, Measure.map_map
    (g := fun z : (α × Space n) × Space m × Space n × Space l =>
      ((z.2.1,z.2.2.1 + z.1.2),z.2.2.2))
    ((measurable_snd.fst.prodMk (measurable_snd.snd.fst.add measurable_fst.snd)).prodMk
      measurable_snd.snd.snd) (hf.prodMap measurable_id)]
  rfl

omit [IsProbabilityMeasure γ] in
theorem comparison
    (hpair : (ρ ⊗ₘ K).map (fun z => (z.1.1,z.2)) = ρ.fst.prod γ)
    (hi : Integrable (fun z => ‖z.1.2 - z.2‖^2) (ρ ⊗ₘ K)) :
    (fresh (raw ρ J)).snd = (raw (ρ.fst.prod γ) J).snd ∧
    CostLow.info (fresh (raw ρ J)) ≤ CostLow.info (raw (ρ.fst.prod γ) J) +
      ENNReal.ofReal ((∫ z, ‖z.1.2 - z.2‖^2 ∂(ρ ⊗ₘ K)) / 2) := by
  let Ω₀ := (α × Space n) × Space n
  let Ω₁ := Ω₀ × Space m × Space n × Space l
  let f : Ω₀ → α × Space n := Prod.fst
  let g : Ω₀ → α × Space n := fun z => (z.1.1,z.2)
  have hf : Measurable f := measurable_fst
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  let P := (Kernel.prodMkRight (Space n) J).comap f hf
  let μ := (ρ ⊗ₘ K) ⊗ₘ P
  let X (z : Ω₁) := (z.2.1,z.2.2.1 + z.1.2)
  let X' (z : Ω₁) := (z.2.1,z.2.2.1 + z.1.1.2)
  let Y (z : Ω₁) := z.2.2.2
  have hx : Measurable X :=
    measurable_snd.fst.prodMk (measurable_snd.snd.fst.add measurable_fst.snd)
  have hx' : Measurable X' :=
    measurable_snd.fst.prodMk (measurable_snd.snd.fst.add measurable_fst.fst.snd)
  have hy : Measurable Y := measurable_snd.snd.snd
  have hp : μ.map (fun z => (X' z,Y z)) = raw ρ J :=
    raw_map ρ J _ hf (Measure.fst_compProd ρ K)
  have hq : μ.map (fun z => (X z,Y z)) = raw (ρ.fst.prod γ) J := by
    have he : P = (Kernel.prodMkRight (Space n) J).comap g hg := by
      ext z s _
      rfl
    unfold μ
    rw [he]
    exact raw_map _ J _ hg hpair
  have hm : MeasurePreserving Prod.fst μ (ρ ⊗ₘ K) :=
    ⟨measurable_fst, Measure.fst_compProd _ P⟩
  let D (z : Ω₀) := ‖z.1.2 - z.2‖^2
  have he : (fun z => ‖(unwrap m n).symm (X' z - X z)‖^2) = D ∘ Prod.fst :=
    funext fun _ => displacement _ _ _ _
  have hd₀ : Integrable D (μ.map Prod.fst) := by rw [hm.map_eq]; exact hi
  have hd : Integrable (fun z => ‖(unwrap m n).symm (X' z - X z)‖^2) μ := by
    rw [he]
    exact hd₀.comp_measurable measurable_fst
  have hv := compare_maps μ hx hx' hy hd
  dsimp only at hv
  have hD : integral μ (D ∘ Prod.fst) = integral (ρ ⊗ₘ K) D := by
    exact (integral_map hm.measurable.aemeasurable hd₀.aestronglyMeasurable).symm.trans
      (congrArg (fun μ₀ => integral μ₀ D) hm.map_eq)
  rw [hp, hq, he, hD] at hv
  exact hv

omit [IsProbabilityMeasure γ] in
/-- After adjoining the tag-dependent readings, the displacement
charge still uses the original unextended coupling. -/
theorem compare
    (hpair : (ρ ⊗ₘ K).map (fun z => (z.1.1,z.2)) = ρ.fst.prod γ)
    (hi : Integrable (fun z => ‖z.1.2 - z.2‖^2) (ρ ⊗ₘ K)) :
    CostLow.info (fresh (raw ρ J)) ≤ CostLow.info (raw (ρ.fst.prod γ) J) +
      ENNReal.ofReal ((∫ z, ‖z.1.2 - z.2‖^2 ∂(ρ ⊗ₘ K)) / 2) :=
  (comparison ρ K γ J hpair hi).2

theorem divergence (b : ℝ)
    (hpair : (ρ ⊗ₘ K).map (fun z => (z.1.1,z.2)) = ρ.fst.prod γ)
    (hi : Integrable (fun z => ‖z.1.2 - z.2‖^2) (ρ ⊗ₘ K)) :
    CostLow.divergence (fresh (raw ρ J)) b ≤ CostLow.divergence (raw (ρ.fst.prod γ) J) b +
      ENNReal.ofReal ((∫ z, ‖z.1.2 - z.2‖^2 ∂(ρ ⊗ₘ K)) / 2) := by
  obtain ⟨hs, hc⟩ := comparison ρ K γ J hpair hi
  exact CostLow.change_side hs hc b

end Six.HotShift

