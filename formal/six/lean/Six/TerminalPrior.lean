import Six.TerminalRefine
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Marginalizing the finite label in the terminal experiment leaves
the original coded symbol and a pilot at the sum of the two variances.
Disintegration then identifies the symbol law almost everywhere. -/

noncomputable section
namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  GaussianInputs InformationDerivative Real Finset Six.Label Six.Comparison
open scoped ENNReal ProbabilityTheory

variable {n : ℕ}

-- The finite pilot disintegration calculation of PilotSeed, here
-- for a test after integrating out the independent heat increment.
private theorem lintegral_dist {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (p : Law I) (g : I → ℝ≥0∞) :
    (∫⁻ i, g i ∂p.dist) = ∑ i, ENNReal.ofReal (p.prob i) * g i := by
  simp only [Law.dist, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    tsum_fintype, smul_eq_mul]

section Pilot

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    (p : Law I) (z : I → Space n) (c : I → C)

private theorem component (i : I) (g : Space n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, ENNReal.ofReal (atom p z i y) * g y) =
      ENNReal.ofReal (p.prob i) * ∫⁻ w, g (z i + w) ∂stdGaussian (Space n) := by
  have hm : Measurable (fun w => g (z i + w)) := hg.comp (measurable_const.add measurable_id)
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal hm,
    ← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (atom p z i y) * g y) (z i)]
  simp only [GaussianBlock.atom_eq, add_sub_cancel_left, ENNReal.ofReal_mul (p.nonneg i),
    mul_assoc, Pi.mul_apply]
  exact lintegral_const_mul _ ((GaussianList.continuous_pdf 1).measurable.ennreal_ofReal.mul hm)

private theorem prior_eval (y : Space n) (g : C → ℝ≥0∞) :
    ENNReal.ofReal (pdf p z y) *
      (∑ j, ENNReal.ofReal ((pilotPrior p z c y).prob j) * g j) =
    ∑ i, ENNReal.ofReal (atom p z i y) * g (c i) := by
  have h (j : C) (i : I) (_ : i ∈ univ) : 0 ≤ if c i = j then atom p z i y else 0 := by
    split
    · exact atom_nonneg _ _ _ _
    · exact le_rfl
  simp only [mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (pdf_pos p z y).le,
    pilotPrior_joint, ENNReal.ofReal_sum_of_nonneg (h _), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (c i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Disintegrate a test of the pilot and a possibly non-injective
function of the transmitted index. -/
private theorem pilot_test (g : Space n → C → ℝ≥0∞) (hg : ∀ j, Measurable (fun y => g y j)) :
    (∑ i, ENNReal.ofReal (p.prob i) *
      ∫⁻ w, g (z i + w) (c i) ∂stdGaussian (Space n)) =
    ∫⁻ y, ∑ j, ENNReal.ofReal ((pilotPrior p z c y).prob j) * g y j ∂output p z := by
  have ha (i : I) : Measurable (atom p z i) := by
    apply Continuous.measurable
    unfold atom Score.component
    fun_prop
  have hd : Measurable (pdf p z) := Finset.measurable_fun_sum _ fun i _ => ha i
  have hm : Measurable (fun y => ∑ j, ENNReal.ofReal ((pilotPrior p z c y).prob j) * g y j) :=
    Finset.measurable_fun_sum _ fun j _ =>
      ((measurable_pi_apply j).comp (pilotPrior_continuous p z c).measurable).ennreal_ofReal.mul (hg j)
  rw [InformationDerivative.output, Empirical.output, lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hm]
  simp only [Pi.mul_apply, prior_eval]
  erw [lintegral_finsetSum _ (fun i _ => (ha i).ennreal_ofReal.mul (hg (c i)))]
  exact sum_congr rfl fun i _ => (component p z i _ (hg (c i))).symm

end Pilot

private theorem total_noise {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 0 ≤ T) :
    MeasurePreserving (fun z : Space n × Space n => √θ • z.1 + z.2)
      ((stdGaussian (Space n)).prod (normal n T)) (normal n (θ+T)) := by
  have ha := mix_law (n := n) 1 hθ hT
  rw [one_pow,one_mul] at ha
  have hs : MeasurePreserving (fun z : Space n => √θ • z)
      (stdGaussian (Space n)) (normal n θ) := ⟨measurable_id.const_smul (√θ),rfl⟩
  have he := ha.comp (hs.prod (MeasurePreserving.id (normal n T)))
  convert he using 1
  funext z
  change _ = √θ • z.1 + (1 : ℝ) • z.2
  rw [one_smul]

variable (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j) {T : ℝ}

local notation "K" => Space d.dimK
local notation "C" => Fin d.count

private theorem omit_label (y : K) (f : C → ℝ≥0∞) :
    (∫⁻ ai, f ai.2 ∂labelKernel x k d s h y) =
      ∑ l, ENNReal.ofReal ((prior x k d y).prob l) * f l := by
  rw [labelKernel, Kernel.lintegral_compProd _ _ _ (measurable_of_finite _)]
  simp only [postKernel_eq,weights_eq,lintegral_dist,mul_sum,← mul_assoc,
    ← ENNReal.ofReal_mul ((s y).weight.nonneg _)]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    mul_nonneg ((s y).weight.nonneg a) (((s y).post a).nonneg l)),(s y).mix]

set_option maxHeartbeats 600000 in
/-- Test the unnormalized terminal pilot and original symbol jointly. -/
private theorem terminal_test (hθ : 0 < k.θ) (hT : 0 ≤ T)
    (f : K × C → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (terminal x k d z,(retained x d z).2) ∂trials x k d s h T) =
      ∑ i, ENNReal.ofReal (x.p.prob i) *
        ∫⁻ w, f (d.pilot (x.X i)+w,d.code i) ∂normal d.dimK (k.θ+T) := by
  let G (y : K) (l : C) := ∫⁻ w, f (√k.θ • y + w,l) ∂normal d.dimK T
  have hm (l : C) : Measurable (fun z : K × K => f (√k.θ • z.1 + z.2,l)) :=
    hf.comp (((measurable_fst.const_smul (√k.θ)).add measurable_snd).prodMk measurable_const)
  have hg (l : C) : Measurable (fun y => G y l) := (hm l).lintegral_prod_right'
  have hu : Measurable (fun z => f (terminal x k d z,(retained x d z).2)) := hf.comp ((terminal_meas x k d).prodMk (retained_meas x d).snd)
  erw [trials, lintegral_prod _ hu.aemeasurable,
    Measure.lintegral_compProd hu.lintegral_prod_right']
  change (∫⁻ y, ∫⁻ ai, G y ai.2 ∂labelKernel x k d s h y ∂law x k d) = _
  simp_rw [omit_label]
  unfold law prior
  rw [← pilot_test x.p (centers x k d) d.code G hg]
  refine sum_congr rfl fun a _ => congrArg (ENNReal.ofReal (x.p.prob a) * ·) ?_
  have hw : Measurable (fun w => f (d.pilot (x.X a)+w,d.code a)) :=
    hf.comp ((measurable_const.add measurable_id).prodMk measurable_const)
  have he := total_noise (n := d.dimK) hθ.le hT
  erw [← he.map_eq,lintegral_map hw he.measurable,
    lintegral_prod _ (hw.comp he.measurable).aemeasurable]
  simp only [Function.comp_apply,G,centers,ShiftLaw.units,smul_add,smul_inv_smul₀ (sqrt_pos.mpr hθ).ne',add_assoc]

private def finalKernel (τ : ℝ) : Kernel K C where
  toFun y := (pilotPrior x.p (ShiftLaw.units (√τ) (fun i => d.pilot (x.X i))) d.code
    ((√τ)⁻¹ • y)).dist
  measurable' := by
    have hm := (pilotPrior_continuous x.p
      (ShiftLaw.units (√τ) (fun i => d.pilot (x.X i))) d.code).measurable.comp
      (measurable_id.const_smul (√τ)⁻¹)
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Law.dist,Measure.sum_apply _ hA,smul_apply,smul_eq_mul,tsum_fintype]
    exact Finset.measurable_fun_sum _ fun z _ =>
      ((measurable_pi_apply z).comp hm).ennreal_ofReal.mul measurable_const

private instance finalKernel_markov (τ : ℝ) : IsMarkovKernel (finalKernel x d τ) where
  isProbabilityMeasure y := by unfold finalKernel; dsimp; infer_instance

set_option maxHeartbeats 700000 in
private theorem terminal_pair_law (hθ : 0 < k.θ) (hT : 0 ≤ T) :
    (terminalLaw x k d s h T) ⊗ₘ (terminalPrior x k d s h T).map Prod.snd =
      (output x.p (ShiftLaw.units (√(k.θ+T)) (fun i => d.pilot (x.X i)))).map
        (fun y => √(k.θ+T) • y) ⊗ₘ finalKernel x d (k.θ+T) := by
  let τ := k.θ+T
  let z := ShiftLaw.units (√τ) (fun i => d.pilot (x.X i))
  have hτ : 0 < τ := add_pos_of_pos_of_nonneg hθ hT
  have hc : Measurable (fun y : K => √τ • y) := measurable_id.const_smul (√τ)
  have : IsProbabilityMeasure (output x.p z) := output_probability _ _
  have : IsProbabilityMeasure ((output x.p z).map (fun y => √τ • y)) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  rw [Measure.compProd_map measurable_snd,terminal_prior_joint,
    Measure.map_map (measurable_id.prodMap measurable_snd)
      ((terminal_meas x k d).prodMk (retained_meas x d))]
  change (trials x k d s h T).map (fun u => (terminal x k d u,(retained x d u).2)) =
    (output x.p z).map (fun y => √τ • y) ⊗ₘ finalKernel x d τ
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf ((terminal_meas x k d).prodMk (retained_meas x d).snd),
    terminal_test x k d s h hθ hT, Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := finalKernel x d τ)) hc]
  let g (y : K) (l : C) := f (√τ • y,l)
  have hg (l : C) : Measurable (fun y => g y l) := hf.comp (hc.prodMk measurable_const)
  refine Eq.trans ?_ ((pilot_test x.p z d.code g hg).trans ?_)
  · refine sum_congr rfl fun a _ => congrArg (ENNReal.ofReal (x.p.prob a) * ·) ?_
    have hm : Measurable (fun w => f (d.pilot (x.X a)+w,d.code a)) :=
      hf.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    rw [normal,lintegral_map hm hc]
    simp only [g,z,ShiftLaw.units,smul_add,smul_inv_smul₀ (sqrt_pos.mpr hτ).ne']
  · apply lintegral_congr
    intro y
    change _ = ∫⁻ l, g y l ∂(pilotPrior x.p z d.code ((√τ)⁻¹ • (√τ • y))).dist
    rw [inv_smul_smul₀ (sqrt_pos.mpr hτ).ne',lintegral_dist]
  exact hf


private theorem terminal_scale (hθ : 0 < k.θ) (hT : 0 ≤ T) :
    terminalLaw x k d s h T = (midLaw x d (k.θ+T)).map (fun y => √(k.θ+T) • y) := by
  have he := congrArg Measure.fst (terminal_pair_law x k d s h hθ hT)
  change ((terminalLaw x k d s h T) ⊗ₘ (terminalPrior x k d s h T).map Prod.snd).fst =
    ((midLaw x d (k.θ+T)).map (fun y => √(k.θ+T) • y) ⊗ₘ finalKernel x d (k.θ+T)).fst at he
  have hm : Measurable (fun y : K => √(k.θ+T) • y) := measurable_id.const_smul (√(k.θ+T))
  have : IsProbabilityMeasure ((midLaw x d (k.θ+T)).map (fun y => √(k.θ+T) • y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsMarkovKernel ((terminalPrior x k d s h T).map Prod.snd) :=
    Kernel.IsMarkovKernel.map _ measurable_snd
  rwa [Measure.fst_compProd,Measure.fst_compProd] at he

/-- Return the unscaled terminal reading to standard Gaussian units. -/
theorem terminal_normal (hθ : 0 < k.θ) (hT : 0 ≤ T) :
    MeasurePreserving (fun y : K => (√(k.θ+T))⁻¹ • y)
      (terminalLaw x k d s h T) (midLaw x d (k.θ+T)) := by
  have ht := sqrt_pos.mpr (add_pos_of_pos_of_nonneg hθ hT)
  have hm : Measurable (fun y : K => (√(k.θ+T))⁻¹ • y) :=
    measurable_id.const_smul (√(k.θ+T))⁻¹
  refine ⟨hm,?_⟩
  have hs : Measurable (fun y : K => √(k.θ+T) • y) := measurable_id.const_smul (√(k.θ+T))
  rw [terminal_scale x k d s h hθ hT,
    Measure.map_map hm hs]
  simp only [Function.comp_def,inv_smul_smul₀ ht.ne', Measure.map_id']

/-- Forgetting the pilot and label in the retained tag recovers the
finite posterior at exactly the total pilot variance. -/
theorem terminal_snd (hθ : 0 < k.θ) (hT : 0 ≤ T) :
    ∀ᵐ y ∂terminalLaw x k d s h T, (terminalPrior x k d s h T y).snd =
      (midPrior x d (k.θ+T) ((√(k.θ+T))⁻¹ • y)).dist := by
  have he : (terminalPrior x k d s h T).map Prod.snd =ᵐ[terminalLaw x k d s h T]
      finalKernel x d (k.θ+T) := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    exact (terminal_pair_law x k d s h hθ hT).trans (congrArg
      (fun μ => μ ⊗ₘ finalKernel x d (k.θ+T)) (terminal_scale x k d s h hθ hT).symm)
  filter_upwards [he] with y hy
  rw [Kernel.map_apply _ measurable_snd] at hy
  exact hy

end Six.PilotCharge
