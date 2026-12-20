import Six.SyncJoinConditional
import Six.TerminalPilot
import Six.TerminalPrior

/-! Identify the pilot marginal of the terminal experiment with the
finite Gaussian mixture defining the measured divergence. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy Letters.InformationDerivative Real Comparison PilotCharge
open scoped ENNReal

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
  {v : Reference} {i j : Row} (h : Record x k d s v i j) {T : ℝ}

abbrev Source := Space d.dimK × LabelIndex x d × Fin d.count

def source := PilotCharge.law x k d ⊗ₘ labelKernel x k d s h

instance source_probability : IsProbabilityMeasure (source x k d s h) := by
  unfold source
  infer_instance

def pilot (z : Source x d) := √k.θ • z.1

theorem pilot_meas : Measurable (pilot x k d) := measurable_fst.const_smul (√k.θ)

set_option maxHeartbeats 600000 in
theorem pilot_lp : MemLp (pilot x k d) 2 (source x k d s h) := by
  have hp : MeasurePreserving Prod.fst (source x k d s h) (PilotCharge.law x k d) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hi : MemLp id 2 (PilotCharge.law x k d) := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    exact (integrable_output x.p (centers x k d) (fun u => ‖u‖^2)).mpr
      (ShiftLaw.mixture_moment x.p (centers x k d)).1
  exact (hi.comp_measurePreserving hp).const_smul (√k.θ)

theorem output_eq {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Law ι) (z : ι → Space n) : output p z = law p.dist z := by
  have he : Smoothed.density p.dist z = Entropy.pdf p z := by
    funext y
    change _ = ∑ i, atom p z i y
    simp only [GaussianBlock.atom_eq, Smoothed.density, Law.integral_dist, smul_eq_mul]
  rw [law, Smoothed.observation_law (measurable_of_finite z), he]
  rfl

theorem terminal_pilot (hθ : 0 < k.θ) (hT : 0 ≤ T) :
    terminalLaw x k d s h T =
      HeatBlocks.law (axes d.dimK) x.p (unitCenters x d) (fun _ => k.θ+T) := by
  let τ := k.θ+T
  let g : Space d.dimK → Space d.dimK := fun y => √τ • y
  let f : Space d.dimK → Space d.dimK := fun y => (√τ)⁻¹ • y
  have ht := (sqrt_pos.mpr (add_pos_of_pos_of_nonneg hθ hT)).ne'
  have hg : Measurable g := measurable_id.const_smul (√τ)
  have hf : Measurable f := measurable_id.const_smul (√τ)⁻¹
  have hn : (terminalLaw x k d s h T).map f = midLaw x d τ :=
    (terminal_normal x k d s h hθ hT).map_eq
  have he : terminalLaw x k d s h T = (midLaw x d τ).map g := by
    rw [← hn, Measure.map_map hg hf]
    have ha : g ∘ f = id := funext fun _ => smul_inv_smul₀ ht _
    rw [ha, Measure.map_id]
  have hm : Measurable (fun z : x.I × Space d.dimK => midCenters x d τ z.1 + z.2) :=
    ((measurable_of_finite _).comp measurable_fst).add measurable_snd
  rw [he, midLaw, output_eq, law, Measure.map_map hg hm, HeatBlocks.law]
  congr 1
  funext z
  change √τ • ((√τ)⁻¹ • unitCenters x d z.1 + z.2) = _
  rw [smul_add, smul_inv_smul₀ ht, HeatBlocks.rootMap, FineRotation.diag_const]

theorem pilot_kl (hθ : 0 < k.θ) (hT : 0 ≤ T) (P : Fin d.dimK → ℝ) (hp : ∀ a, 0 ≤ P a) :
    2 * (klDiv (terminalLaw x k d s h T)
      (HeatBlocks.gaussian (axes d.dimK) (fun a => P a+k.θ+T))).toReal =
    FramePilotRef.atHeat x d P (k.θ+T) := by
  have ht := add_pos_of_pos_of_nonneg hθ hT
  have hp' (a) := add_pos_of_nonneg_of_pos (hp a) ht
  have hd := HeatBlocks.D_nonneg (axes d.dimK) x.p (unitCenters x d) P (fun _ => k.θ+T)
    (fun _ => ht) hp'
  rw [terminal_pilot x k d s h hθ hT,
    show (fun a => P a+k.θ+T) = (fun a => P a+(k.θ+T)) from funext fun _ => add_assoc _ _ _,
    HeatBlocks.D_kl _ _ _ P _ (fun _ => ht) hp', ENNReal.toReal_ofReal (by positivity)]
  unfold FramePilotRef.atHeat
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Six.SyncJoin
