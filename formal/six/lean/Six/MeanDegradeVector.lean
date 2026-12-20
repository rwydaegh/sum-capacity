import Six.SyncJoinInitial
import Six.MeanDegradeInput
import Six.HeatBlocksLaw

/-! The second input of the synchronized flow. Undo the diagonal
amplitude on the low block and normalize the high block by √q.
The flow then sees exactly the displacement paid by the coupling. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real SyncJoin HeatBlocks
open scoped ENNReal

variable {n m : ℕ} (s : Setup n m)

def encode (z : Space n) (w : Space m) : Space (n+m) :=
  stack (inverseRoot (axes n) s.a z) ((√s.q)⁻¹ • w)

theorem displaced (z : Space n) (w : Space m) :
    s.displacement (encode s z w) = z := by
  unfold encode stack pack Setup.displacement fstMap
  change rootMap (axes n) s.a
    ((unstack n m) ((unstack n m).symm (_, _))).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact rootMap_inv _ _ s.a_pos _

theorem encoded_high (z : Space n) (w : Space m) :
    sndMap n m (encode s z w) = (√s.q)⁻¹ • w := by
  unfold encode stack pack sndMap
  change ((unstack n m) ((unstack n m).symm (_, _))).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem decoded (x : Space (n+m)) (z : Space n) (w : Space m) :
    s.high x (encode s z w) = sndMap n m x + w := by
  change sndMap n m x + √s.q • sndMap n m (encode s z w) = _
  rw [encoded_high,smul_inv_smul₀ (sqrt_pos.mpr (s.hd.trans_le s.hdq)).ne']

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → Space n} {W : Ω → Space m}

theorem encode_meas (hd : Measurable D) (hw : Measurable W) :
    Measurable (fun ω => encode s (D ω) (W ω)) :=
  (pack n m).measurable.comp
    (((inverseRoot (axes n) s.a).continuous.measurable.comp hd).prodMk
      (hw.const_smul (√s.q)⁻¹))

theorem encode_lp (hd : Measurable D) (hw : Measurable W)
    (hi : MemLp D 2 μ) (hj : MemLp W 2 μ) :
    MemLp (fun ω => encode s (D ω) (W ω)) 2 μ :=
  join_lp ((inverseRoot (axes n) s.a).continuous.measurable.comp hd)
    (hw.const_smul (√s.q)⁻¹) (hi.continuousLinearMap_comp _)
    (hj.const_smul (√s.q)⁻¹)

theorem encode_center [IsProbabilityMeasure μ]
    (hi : MemLp D 2 μ) (hj : MemLp W 2 μ)
    (hd : ∫ ω, D ω ∂μ = 0) (hw : ∫ ω, W ω ∂μ = 0) :
    ∫ ω, encode s (D ω) (W ω) ∂μ = 0 := by
  let L := (unstack n m).symm.toContinuousLinearMap
  let M := inverseRoot (axes n) s.a
  have ha := hi.integrable (by norm_num)
  have hm := M.integrable_comp ha
  have hg : Integrable (fun ω => (√s.q)⁻¹ • W ω) μ := (hj.const_smul (√s.q)⁻¹).integrable (by norm_num)
  change (∫ ω, L (M (D ω),(√s.q)⁻¹ • W ω) ∂μ) = 0
  rw [L.integral_comp_comm (hm.prodMk hg), integral_pair hm hg]
  rw [M.integral_comp_comm ha, integral_smul,hd,hw,map_zero,smul_zero]
  exact map_zero L

theorem encode_power (μ : Measure Ω) (D : Ω → Space n) (W : Ω → Space m) :
    s.power μ (fun ω => encode s (D ω) (W ω)) = ∫ ω, ‖D ω‖^2 ∂μ := by
  have he (ω : Ω) : s.offset (encode s (D ω) (W ω)) = stack (D ω) (0 : Space m) := by
    rw [Setup.offset_stack]
    exact congrArg (fun z => stack z (0 : Space m)) (displaced s _ _)
  simp only [Setup.power,he,stack_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

end Six.MeanDegrade
