import Six.OutputErrorCanonical
import Six.OutputAxesPair
import Six.MeanDegradeCenter
import Six.HotActual

/-! Restore the first pilot observation from a posterior letter.
At heat t the two pilot blocks receive increments t - θ and 1 - θ.
The residual block is independent Gaussian noise at unit heat. -/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  PilotCharge Comparison OutputSecond GaussianInputs FrameLabel HotAugment
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "I" => Fin F.dimK ⊕ Fin F.dimV
local notation "l" => Fintype.card (Sᶜ : Finset (Fin F.dimK))
local notation "b" => Fintype.card S
local notation "U" => Space l
local notation "V" => Space b
local notation "A" => Space F.dimV
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "E" => terminalAxes x F
local notation "J" => selected x F S
local notation "c" => Fintype.card (J)
local notation "r" => Fintype.card ((J)ᶜ : Finset I)
local notation "W" => LowAxes.split e S
local notation "σ" => x.p.dist.map (HotDraw.signal x F W)
local notation "ρ" => SyncJoin.source x k F s h

private def index : ↥S ≃ ↥(J) :=
  Finset.equivMap ⟨Sum.inl,fun _ _ h' => Sum.inl.inj h'⟩ S

private def picked : Space c ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (((Fintype.equivFin S).symm.trans (index x F S)).trans (Fintype.equivFin (J))).symm

private theorem picked_read (z : Space n) :
    picked x F S (project E J z) = project e S (F.pilot z) := by
  ext u
  let a := (Fintype.equivFin S).symm u
  let t := index x F S a
  change ⟪(E) ((Fintype.equivFin (J)).symm (Fintype.equivFin (J) t)).val,z⟫ =
    ⟪e a.val,F.pilot z⟫
  rw [Equiv.symm_apply_apply,EuclideanSpace.basisFun_inner]
  exact terminalAxes_inl x F z a.val

private def remaining : PairChange (project E (J)ᶜ) ((project e Sᶜ).comp F.pilot) F.part :=
  pairChange _ _ _ (complement_onto E J) (by
    have hu := dimensions E J
    have hv := dimensions e S
    have hf := F.dims
    have hs : c = b := Fintype.card_congr (index x F S).symm
    omega) (by
    intro z
    have hu := orthogonal E J z
    have hv := orthogonal e S (F.pilot z)
    rw [← picked_read x F S,LinearIsometryEquiv.norm_map] at hv
    rw [LinearMap.comp_apply]
    linarith only [hu,hv,F.orthogonal z])

local notation "f₀" => LinearIsometryEquiv.toMeasurableEquiv (picked x F S)
local notation "g₀" => PairChange.equiv (remaining x F S)

private theorem selected_read (t : ℝ) :
    (LowConditional.joint E x.p x.X J (fun i => if i ∈ J then t else 1)).map
      (Prod.map g₀ f₀) = HotAugment.add σ 1 1 t := by
  have hn : MeasurePreserving g₀ (normal r 1) ((normal l 1).prod (normal F.dimV 1)) :=
    ⟨(g₀).measurable,(remaining x F S).normal_map 1⟩
  have hm := (MeasurePreserving.id x.p.dist).prod (hn.prod
    (MeanDegrade.normal_map (picked x F S) t))
  have hs : Measurable (fun z : x.I × Space r × Space c =>
      (project E (J)ᶜ (x.X z.1) + z.2.1,project E J (x.X z.1) + z.2.2)) :=
    (((measurable_of_finite (project E (J)ᶜ ∘ x.X)).comp measurable_fst).add
      measurable_snd.fst).prodMk (((measurable_of_finite (project E J ∘ x.X)).comp
        measurable_fst).add measurable_snd.snd)
  have ht := measurable_of_finite (HotDraw.signal x F W)
  rw [LowConditional.two_heats _ _ _ _ _ (u := 1) (t := t)
    (fun _ hi => ite_eq_right (Finset.mem_compl.mp hi)) (fun _ hi => ite_eq_left hi),
    Measure.map_map ((g₀).measurable.prodMap (f₀).measurable) hs,
    HotAugment.add,NoisyDisclosure.append_map _ _ (f := fun z => z.1 + z.2)
      ht (measurable_fst.add measurable_snd),HotAugment.ν,← hm.map_eq]
  erw [
    Measure.map_map ((ht.comp measurable_fst).add measurable_snd) hm.measurable]
  congr 1
  funext z
  change ((g₀) (project E (J)ᶜ (x.X z.1) + z.2.1),
    picked x F S (project E J (x.X z.1) + z.2.2)) = _
  rw [(remaining x F S).add,(remaining x F S).read,map_add,picked_read]
  rfl

private theorem pilot_signal (hθ : 0 < k.θ) :
    MeasurePreserving (fun z : SyncJoin.Source x F =>
      HotDraw.triple x k F W (MeanDegrade.tag x F z,z.2.2)) ρ
      (HotAugment.add σ k.θ 0 k.θ) := by
  have hh : MeasurePreserving (fun z : SyncJoin.Source x F =>
      (MeanDegrade.tag x F z,z.2.2)) ρ (hotJoint x k F s h) :=
    ⟨(MeanDegrade.tag_meas x F).prodMk measurable_snd.snd,MeanDegrade.joint x k F s h⟩
  have hp : MeasurePreserving (HotDraw.triple x k F W) (hotJoint x k F s h)
      (HotAugment.add σ k.θ 0 k.θ) :=
    ⟨HotDraw.triple_meas x k F W, HotDraw.pilot_put x k F s h W
      (hot_normal x F S k.θ) (LowAxes.split_add e S) hθ⟩
  exact hp.comp hh

private theorem clean_observation {t : ℝ} (hθ : 0 < k.θ) (ht : k.θ < t) (ht' : t ≤ 1) :
    HeatShift.observation (cleanLaw x k F s h S) (cleanHigh x k F S) (cleanSide x k F S)
      (normal b (t-k.θ)) = (HotAugment.add σ 1 1 t).map Prod.swap := by
  let M := HotAugment.add σ k.θ 0 k.θ
  let : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite
      (HotDraw.signal x F W)).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure M := by unfold M; infer_instance
  have hn : MeasurePreserving (fun z : U => √(1-k.θ) • z)
      (stdGaussian U) (normal l (1-k.θ)) := ⟨measurable_id.const_smul (√(1-k.θ)),rfl⟩
  have ha : MeasurePreserving id (stdGaussian A) (normal F.dimV 1) :=
    ⟨measurable_id,by simp [normal]⟩
  have h₀ := (measurePreserving_prodAssoc M (normal l (1-k.θ)) (normal F.dimV 1)).comp
    (((pilot_signal x k F s h S hθ).prod hn).prod ha)
  have h₁ := (measurePreserving_prodAssoc M ((normal l (1-k.θ)).prod (normal F.dimV 1))
    (normal b (t-k.θ))).comp (h₀.prod (MeasurePreserving.id (normal b (t-k.θ))))
  have he := HotAugment.add_add σ hθ.le le_rfl hθ.le (sub_nonneg.mpr (ht.le.trans ht'))
    zero_le_one (sub_nonneg.mpr ht.le)
  rw [add_sub_cancel,zero_add,add_sub_cancel] at he
  erw [← he,HotAugment.add,HotAugment.ν,← h₁.map_eq,
    Measure.map_map (measurable_fst.add measurable_snd) h₁.measurable,
    Measure.map_map measurable_swap ((measurable_fst.add measurable_snd).comp h₁.measurable)]
  rfl

theorem physical (p : ℝ) {t : ℝ} (hθ : 0 < k.θ) (ht : k.θ < t) (ht' : t ≤ 1) :
    Physical x k F s h S p t := by
  refine ⟨f₀,g₀,(MeanDegrade.normal_map (picked x F S) (p+t)).map_eq,?_⟩
  rw [clean_observation x k F s h S hθ ht ht',← selected_read,
    Measure.map_map measurable_swap ((g₀).measurable.prodMap (f₀).measurable)]
  rfl

end Six.OutputError.Pilot
