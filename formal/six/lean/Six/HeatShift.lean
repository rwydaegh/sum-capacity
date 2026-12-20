import Six.Basic
import Letters.SharedLabels
import Letters.ListIndex

/-!
# Gaussian continuation with a coupled change of signal

The displacement may depend on the input through an arbitrary coupling. We
first keep that displacement, change the law of the independent Gaussian,
and finally forget the extra variable. Divergences here are in ordinary
nats. The factor of two in the denominator disappears in doubled units.
-/

noncomputable section

namespace Six.HeatShift

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

section Standard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem translate_density (x : E) :
    (stdGaussian E).map (fun z => x + z) =
      volume.withDensity (fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - x))) := by
  have h : Measurable (fun z => x + z) := measurable_const.add measurable_id
  ext s hs
  rw [Measure.map_apply h hs, ← GaussianList.gaussian_one, GaussianList.gaussian,
    Empirical.output, withDensity_apply _ (hs.preimage h), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage h),
    ← lintegral_indicator hs, ← lintegral_add_left_eq_self
      (s.indicator fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - x))) x]
  apply lintegral_congr
  intro z
  simp [Set.indicator]
  rfl

/-- Relative entropy of a translated standard Gaussian. -/
theorem translate_kl (x : E) :
    klDiv ((stdGaussian E).map (fun z => x + z)) (stdGaussian E) =
      ENNReal.ofReal (‖x‖ ^ 2 / 2) := by
  let ρ := (stdGaussian E).map (fun z => x + z)
  have hm : Measurable (fun z => x + z) := measurable_const.add measurable_id
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hρ : ρ = volume.withDensity (fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - x))) :=
    translate_density x
  have hac : ρ ≪ volume := by rw [hρ]; exact withDensity_absolutelyContinuous _ _
  have hf := (GaussianList.continuous_pdf (E := E) 1).measurable.ennreal_ofReal
  have hn : ∀ᵐ y : E, ENNReal.ofReal (GaussianList.pdf 1 y) ≠ 0 :=
    ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (GaussianList.pdf_pos one_pos y)).ne'
  have hg : stdGaussian E = volume.withDensity
      (fun z => ENNReal.ofReal (GaussianList.pdf 1 z)) := (GaussianList.gaussian_one E).symm
  have ha : ρ ≪ stdGaussian E := by
    rw [hg]
    exact hac.trans (withDensity_absolutelyContinuous' hf.aemeasurable hn)
  have hd : ρ.rnDeriv volume =ᵐ[volume]
      fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - x)) := by
    rw [hρ]
    exact Measure.rnDeriv_withDensity volume (hf.comp (measurable_id.sub measurable_const))
  let f : E → ℝ := fun y => ⟪x, y - x⟫ + ‖x‖ ^ 2 / 2
  have he : llr ρ (stdGaussian E) =ᵐ[ρ] f := by
    apply hac.ae_le
    filter_upwards [hd, Measure.rnDeriv_withDensity_right ρ volume hf.aemeasurable hn
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] with y hy hy'
    rw [hg]
    change Real.log ((ρ.rnDeriv (volume.withDensity
      (fun z => ENNReal.ofReal (GaussianList.pdf 1 z))) y).toReal) = _
    rw [hy', hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos y).le,
      ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos (y - x)).le,
      Real.log_mul (inv_ne_zero (GaussianList.pdf_pos one_pos y).ne')
        (GaussianList.pdf_pos one_pos (y - x)).ne', Real.log_inv]
    have hn' : GaussianList.mass E 1 ≠ 0 := by unfold GaussianList.mass; positivity
    simp only [GaussianList.pdf, Real.log_div (Real.exp_pos _).ne' hn', Real.log_exp,
      norm_sub_sq_real, f, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  have hi : Integrable (fun z : E => z) (stdGaussian E) := IsGaussian.integrable_id
  have hi' : Integrable (fun z : E => ⟪x,z⟫) (stdGaussian E) := hi.const_inner x
  have hf' : Measurable f := by unfold f; fun_prop
  have hfi : Integrable f ρ := by
    apply (integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable).mpr
    simpa only [Function.comp_def, f, add_sub_cancel_left] using
      hi'.fun_add (integrable_const (‖x‖ ^ 2 / 2))
  rw [klDiv_of_ac_of_integrable ha (hfi.congr he.symm), integral_congr_ae he,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  unfold ρ
  rw [integral_map hm.aemeasurable hf'.aestronglyMeasurable]
  simp only [f, add_sub_cancel_left]
  rw [integral_add hi' (integrable_const _), integral_inner hi, integral_id_stdGaussian,
    inner_zero_right, zero_add, integral_const, probReal_univ, one_smul]

end Standard

section Coupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

private def displaced : Kernel (A × E) E where
  toFun w := (stdGaussian E).map (fun z => w.2 + z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : Measurable (fun z : (A × E) × E => z.1.2 + z.2) := by fun_prop
    convert measurable_measure_prodMk_left (ν := stdGaussian E) (hs.preimage h) using 1
    funext w
    exact Measure.map_apply (measurable_const.add measurable_id) hs

private instance : IsMarkovKernel (displaced (A := A) (E := E)) where
  isProbabilityMeasure _ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const.add measurable_id).aemeasurable).mpr inferInstance

private theorem displaced_kl (μ : Measure (A × E)) [IsProbabilityMeasure μ] :
    klDiv (μ ⊗ₘ displaced) (μ ⊗ₘ Kernel.const _ (stdGaussian E)) =
      ∫⁻ w, ENNReal.ofReal (‖w.2‖ ^ 2 / 2) ∂μ := by
  have h (w : A × E) : klDiv (displaced w) (Kernel.const _ (stdGaussian E) w) =
      ENNReal.ofReal (‖w.2‖ ^ 2 / 2) := translate_kl w.2
  rw [SharedLabels.conditional_kl _ _ _ (fun w =>
    (klDiv_ne_top_iff.mp ((h w).trans_ne ENNReal.ofReal_ne_top)).1)]
  simp_rw [h]

private theorem displaced_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → A} {D : Ω → E} (hX : Measurable X) (hD : Measurable D) :
    ((μ.map (fun ω => (X ω, D ω))) ⊗ₘ displaced).map
      (fun z : (A × E) × E => (z.1.1,z.2)) =
      (μ.prod (stdGaussian E)).map (fun z => (X z.1,D z.1 + z.2)) := by
  have h := hX.prodMk hD
  have h₁ : Measurable (fun z : (A × E) × E => (z.1.1,z.2)) := by fun_prop
  have h₂ : Measurable (fun z : Ω × E => (X z.1,D z.1 + z.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply h₁ hs, Measure.compProd_apply (hs.preimage h₁),
    Measure.map_apply h₂ hs, Measure.prod_apply (hs.preimage h₂),
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := displaced) (hs.preimage h₁)) h]
  refine lintegral_congr fun ω => ?_
  exact Measure.map_apply (measurable_const.add measurable_id)
    ((hs.preimage h₁).preimage measurable_prodMk_left)

/-- Change the center of the fresh noise by a random vector D and keep
an arbitrary earlier observation X. The reference samples Q and an
independent standard Gaussian. -/
theorem coupled (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Measure A)
    [IsProbabilityMeasure Q] {X : Ω → A} {D : Ω → E}
    (hX : Measurable X) (hD : Measurable D) (hi : Integrable (fun ω => ‖D ω‖ ^ 2) μ) :
    klDiv ((μ.prod (stdGaussian E)).map (fun z => (X z.1,D z.1 + z.2)))
      (Q.prod (stdGaussian E)) ≤ klDiv (μ.map X) Q +
        ENNReal.ofReal ((∫ ω, ‖D ω‖ ^ 2 ∂μ) / 2) := by
  let κ := condDistrib D X μ
  let ρ := μ.map fun ω => (X ω,D ω)
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hD).aemeasurable).mpr inferInstance
  let L : Kernel (A × E) E := Kernel.const _ (stdGaussian E)
  let r : (A × E) × E → A × E := fun z => (z.1.1,z.2)
  have hc : klDiv ρ (Q ⊗ₘ κ) = klDiv (μ.map X) Q := by
    have e : (μ.map X) ⊗ₘ κ = ρ := compProd_map_condDistrib hX.aemeasurable hD.aemeasurable
    rw [← e, klDiv_compProd_left]
  have hr : ((Q ⊗ₘ κ) ⊗ₘ L).map r = Q.prod (stdGaussian E) := by
    rw [show L = Kernel.const _ (stdGaussian E) from rfl, Measure.compProd_const]
    have h := Measure.map_prod_map (Q ⊗ₘ κ) (stdGaussian E) measurable_fst measurable_id
    rw [Measure.map_id, ← Measure.fst, Measure.fst_compProd] at h
    exact h.symm
  have hu := klDiv_map_le (ρ ⊗ₘ displaced) ((Q ⊗ₘ κ) ⊗ₘ L)
    (show Measurable r from measurable_fst.fst.prodMk measurable_snd)
  rw [hr, klDiv_compProd_eq_add, hc, show L = Kernel.const _ (stdGaussian E) from rfl,
    displaced_kl] at hu
  rw [← displaced_map μ hX hD]
  refine hu.trans_eq (congrArg (klDiv (μ.map X) Q + ·) ?_)
  unfold ρ
  rw [lintegral_map (by fun_prop) (hX.prodMk hD), ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (hi.div_const 2) (ae_of_all _ fun _ => by positivity)]

end Coupling

section Heat

open Letters.Channel.GaussianInputs Real

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {n : ℕ}

/-- The same bound in units of heat t. -/
theorem coupled_normal (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Measure A)
    [IsProbabilityMeasure Q] {X : Ω → A} {D : Ω → Space n}
    (hX : Measurable X) (hD : Measurable D) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => ‖D ω‖ ^ 2) μ) :
    klDiv ((μ.prod (normal n t)).map (fun z => (X z.1,D z.1 + z.2)))
      (Q.prod (normal n t)) ≤ klDiv (μ.map X) Q +
        ENNReal.ofReal ((∫ ω, ‖D ω‖ ^ 2 ∂μ) / (2*t)) := by
  let d : Ω → Space n := fun ω => (√t)⁻¹ • D ω
  have hd : Measurable d := hD.const_smul (√t)⁻¹
  have hn : (fun ω => ‖d ω‖ ^ 2) = fun ω => t⁻¹ * ‖D ω‖ ^ 2 := by
    funext ω
    rw [show d ω = (√t)⁻¹ • D ω from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, Real.sq_sqrt ht.le]
  have hi' : Integrable (fun ω => ‖d ω‖ ^ 2) μ := by rw [hn]; exact hi.const_mul _
  have hs : Measurable (fun z : Space n => √t • z) := measurable_id.const_smul (√t)
  have hm : Measurable (fun z : A × Space n => (z.1,√t • z.2)) := by fun_prop
  have h := (klDiv_map_le _ _ hm).trans (coupled μ Q hX hd hi')
  have hq : (Q.prod (stdGaussian (Space n))).map (fun z => (z.1,√t • z.2)) =
      Q.prod (normal n t) := by
    have he := Measure.map_prod_map Q (stdGaussian (Space n)) measurable_id hs
    rw [Measure.map_id] at he
    exact he.symm
  have hp := Measure.map_prod_map μ (stdGaussian (Space n)) measurable_id hs
  rw [Measure.map_id] at hp
  rw [hq, Measure.map_map hm (by fun_prop), hn, integral_const_mul,
    show ∀ a : ℝ, (t⁻¹ * a) / 2 = a / (2*t) from fun a => by ring] at h
  rw [show μ.prod (normal n t) = _ from hp, Measure.map_map (by fun_prop) (by fun_prop)]
  refine le_trans (le_of_eq ?_) h
  refine congrArg (fun m => klDiv m (Q.prod (normal n t))) (congrArg (Measure.map · _)
    (funext fun z => ?_))
  simp only [Function.comp_def, Prod.map, id_eq, d, smul_add, smul_inv_smul₀
    (sqrt_pos.mpr ht).ne']

/-- Relative entropy after adding fresh Gaussian noise to a changed observation,
relative to any law passed through the original Gaussian channel. -/
theorem shift (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Measure (Space n))
    [IsProbabilityMeasure Q] {X X' : Ω → Space n} (hX : Measurable X) (hX' : Measurable X')
    {t : ℝ} (ht : 0 < t) (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ) :
    klDiv (((μ.map X').prod (normal n t)).map (fun z => z.1 + z.2))
      ((Q.prod (normal n t)).map (fun z => z.1 + z.2)) ≤
      klDiv (μ.map X) Q + ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2 * t)) := by
  have hm : Measurable (fun z : Space n × Space n => z.1 + z.2) := by fun_prop
  have h := (klDiv_map_le _ _ hm).trans (coupled_normal μ Q hX (hX'.sub hX) ht hi)
  have he := Measure.map_prod_map μ (normal n t) hX' measurable_id
  rw [Measure.map_id] at he
  rw [he, Measure.map_map hm (by fun_prop)]
  rw [Measure.map_map hm (by fun_prop)] at h
  simpa only [Function.comp_def, Prod.map, id_eq, Pi.sub_apply, ← add_assoc,
    add_sub_cancel] using h

/-- Continuation at a Gaussian reference. -/
theorem gaussian (μ : Measure Ω) [IsProbabilityMeasure μ] {X X' : Ω → Space n}
    (hX : Measurable X) (hX' : Measurable X') {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t)
    (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ) :
    klDiv (((μ.map X').prod (normal n t)).map (fun z => z.1 + z.2)) (normal n (p+t)) ≤
      klDiv (μ.map X) (normal n p) + ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) := by
  have h := (mix_law (n := n) 1 hp ht.le).map_eq
  have hm : mix (n := n) 1 = (fun z => z.1 + z.2) := by funext z; simp [mix]
  simp only [hm, one_pow, one_mul] at h
  rw [← h]
  exact shift μ (normal n p) hX hX' ht hi

end Heat

section WithSide

variable {F A Ω : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [MeasurableSpace A] [MeasurableSpace Ω]

/-- Joint law of a noisy signal and a side observation V. -/
def observation (μ : Measure Ω) (X : Ω → F) (V : Ω → A) (ν : Measure F) :
    Measure (F × A) := (μ.prod ν).map (fun z => (X z.1 + z.2,V z.1))

theorem observation_fst (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → F} {V : Ω → A} (hX : Measurable X) (hV : Measurable V) (ν : Measure F)
    [IsProbabilityMeasure ν] :
    (observation μ X V ν).fst = ((μ.map X).prod ν).map (fun z => z.1 + z.2) := by
  have he := Measure.map_prod_map μ ν hX measurable_id
  rw [Measure.map_id] at he
  rw [observation, Measure.fst_map_prodMk (by fun_prop) (by fun_prop), he,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem observation_snd (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → F} {V : Ω → A} (hX : Measurable X) (hV : Measurable V) (ν : Measure F)
    [IsProbabilityMeasure ν] :
    (observation μ X V ν).snd = μ.map V := by
  rw [observation, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
  change (μ.prod ν).map (V ∘ Prod.fst) = _
  rw [← Measure.map_map hV measurable_fst, ← Measure.fst, Measure.fst_prod]

private theorem add_reference (Q : Measure F) (R : Measure A) (ν : Measure F)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure ν] :
    ((Q.prod R).prod ν).map (fun z => (z.1.1 + z.2,z.1.2)) =
      ((Q.prod ν).map (fun z => z.1 + z.2)).prod R := by
  have he : MeasurePreserving (fun z : (F × A) × F => ((z.1.1,z.2),z.1.2))
      ((Q.prod R).prod ν) ((Q.prod ν).prod R) :=
    ((measurePreserving_prodAssoc Q ν R).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id Q).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc Q R ν))
  have hm : Measurable (fun z : F × F => z.1 + z.2) := by fun_prop
  have h := Measure.map_prod_map (Q.prod ν) R hm measurable_id
  rw [Measure.map_id] at h
  rw [h, ← he.map_eq, Measure.map_map (hm.prodMap measurable_id) he.measurable]
  rfl

/-- Keep a second variable and any fixed product reference. -/
theorem joint_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Q : Measure (Space n)) [IsProbabilityMeasure Q]
    (R : Measure A) [IsProbabilityMeasure R]
    {X X' : Ω → Space n} {V : Ω → A} (hX : Measurable X) (hX' : Measurable X')
    (hV : Measurable V) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ) :
    let ν := GaussianInputs.normal n t
    klDiv (observation μ X' V ν) (((Q.prod ν).map (fun z => z.1 + z.2)).prod R) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) (Q.prod R) +
        ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) := by
  intro ν
  have hm : Measurable (fun z : (Space n × A) × Space n => (z.1.1 + z.2,z.1.2)) := by
    fun_prop
  have h := (klDiv_map_le _ _ hm).trans
    (coupled_normal μ (Q.prod R) (hX.prodMk hV) (hX'.sub hX) ht hi)
  rw [add_reference, Measure.map_map hm (by fun_prop)] at h
  simpa only [observation, ν, Function.comp_def, Pi.sub_apply, ← add_assoc,
    add_sub_cancel] using h

/-- Conditional relative entropy in the form of a joint divergence from
the product of the reference and the actual side marginal. -/
theorem conditional_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Q : Measure (Space n)) [IsProbabilityMeasure Q]
    {X X' : Ω → Space n} {V : Ω → A} (hX : Measurable X) (hX' : Measurable X')
    (hV : Measurable V) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ) :
    let ν := GaussianInputs.normal n t
    klDiv (observation μ X' V ν) (((Q.prod ν).map (fun z => z.1 + z.2)).prod (μ.map V)) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) (Q.prod (μ.map V)) +
        ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) := by
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  exact joint_shift μ Q (μ.map V) hX hX' hV ht hi

omit [NormedAddCommGroup F] [BorelSpace F] [SecondCountableTopology F] in
/-- The extra divergence caused by using a fixed reference for the
first marginal is nonnegative. -/
theorem information_le [StandardBorelSpace A] [Nonempty A]
    (ρ : Measure (F × A)) [IsProbabilityMeasure ρ]
    (Q : Measure F) [IsProbabilityMeasure Q] :
    klDiv ρ (ρ.fst.prod ρ.snd) ≤ klDiv ρ (Q.prod ρ.snd) := by
  rw [ListIndex.chain ρ Q ρ.snd]
  exact le_add_self

/-- The information about V after Gaussian continuation is at most the
initial information plus the mean square coupling cost in noise units. -/
theorem information [StandardBorelSpace A] [Nonempty A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {X X' : Ω → Space n} {V : Ω → A}
    (hX : Measurable X) (hX' : Measurable X') (hV : Measurable V)
    {t : ℝ} (ht : 0 < t) (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ) :
    let ν := GaussianInputs.normal n t
    let ρ := observation μ X' V ν
    klDiv ρ (ρ.fst.prod ρ.snd) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) ((μ.map X).prod (μ.map V)) +
        ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) := by
  intro ν ρ
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Q := ((μ.map X).prod ν).map (fun z => z.1 + z.2)
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine (information_le ρ Q).trans ?_
  rw [show ρ.snd = μ.map V from observation_snd μ hX' hV ν]
  exact conditional_shift μ _ hX hX' hV ht hi

end WithSide

section MovingSide

open Letters.Channel.GaussianInputs

variable {F A Ω : Type*} [MeasurableSpace F] [MeasurableSpace A] [MeasurableSpace Ω]

/-- Changing the order of the two observations preserves relative entropy. -/
theorem swap (P Q : Measure (F × A)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (P.map Prod.swap) (Q.map Prod.swap) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le _ _ measurable_swap) ?_
  have h := klDiv_map_le (P.map Prod.swap) (Q.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap, Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : F × A → F × A) = id from rfl, Measure.map_id, Measure.map_id] at h
  exact h

/-- Drop the extra cost of a mismatched reference on the second coordinate. -/
theorem replace_side [StandardBorelSpace F] [Nonempty F]
    (ρ : Measure (F × A)) [IsProbabilityMeasure ρ]
    (Q : Measure F) [IsProbabilityMeasure Q] (R : Measure A) [IsProbabilityMeasure R] :
    klDiv ρ (Q.prod ρ.snd) ≤ klDiv ρ (Q.prod R) := by
  rw [← swap ρ (Q.prod ρ.snd), ← swap ρ (Q.prod R), Measure.prod_swap, Measure.prod_swap,
    ListIndex.chain (ρ.map Prod.swap) R Q]
  unfold ListIndex.info
  rw [Measure.fst_map_swap]
  exact le_add_self

/-- Simultaneous displacements on two blocks. The last fresh noises
are independent. The signals in the coupling can have arbitrary dependence. -/
theorem blocks (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ}
    (Q : Measure (Space n)) [IsProbabilityMeasure Q]
    (R : Measure (Space m)) [IsProbabilityMeasure R]
    {X X' : Ω → Space n} {V V' : Ω → Space m}
    (hX : Measurable X) (hX' : Measurable X') (hV : Measurable V) (hV' : Measurable V')
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ)
    (hj : Integrable (fun ω => ‖V' ω - V ω‖ ^ 2) μ) :
    let ν := normal n t
    let η := normal m r
    let ρ := ((μ.prod ν).prod η).map (fun z => (X' z.1.1 + z.1.2, V' z.1.1 + z.2))
    klDiv ρ (((Q.prod ν).map (fun z => z.1 + z.2)).prod
      ((R.prod η).map (fun z => z.1 + z.2))) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) (Q.prod R) +
        ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) +
        ENNReal.ofReal ((∫ ω, ‖V' ω - V ω‖ ^ 2 ∂μ) / (2*r)) := by
  intro ν η ρ
  let Q₁ := (Q.prod ν).map (fun z => z.1 + z.2)
  let R₁ := (R.prod η).map (fun z => z.1 + z.2)
  let : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let : IsProbabilityMeasure R₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Y : Ω × Space n → Space n := fun z => X' z.1 + z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  let P := observation μ X' V ν
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h₁ := joint_shift μ Q R hX hX' hV ht hi
  have h₂ := joint_shift (μ.prod ν) R Q₁ (hV.comp measurable_fst) (hV'.comp measurable_fst)
    hY hr (hj.comp_fst ν)
  have he : P.map Prod.swap = (μ.prod ν).map (fun z => (V z.1,Y z)) := by
    unfold P observation
    rw [Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have he' : ρ.map Prod.swap = observation (μ.prod ν) (V' ∘ Prod.fst) Y η := by
    unfold ρ
    rw [Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have he'' : (∫ z, ‖(V' ∘ Prod.fst) z - (V ∘ Prod.fst) z‖ ^ 2 ∂μ.prod ν) =
      ∫ ω, ‖V' ω - V ω‖ ^ 2 ∂μ := by
    simp only [Function.comp_apply]
    rw [integral_fun_fst (fun ω => ‖V' ω - V ω‖ ^ 2), probReal_univ, one_smul]
  change klDiv ρ (Q₁.prod R₁) ≤ _
  rw [← swap ρ (Q₁.prod R₁), he', Measure.prod_swap]
  rw [he''] at h₂
  refine h₂.trans (add_le_add_left ?_ _)
  change klDiv P (Q₁.prod R) ≤ _ at h₁
  rw [← swap P (Q₁.prod R), he, Measure.prod_swap] at h₁
  exact h₁

/-- Conditional Gaussian continuation when the side observation may also
move and has its own independent increment of noise. -/
theorem side (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ}
    {X X' : Ω → Space n} {V V' : Ω → Space m}
    (hX : Measurable X) (hX' : Measurable X') (hV : Measurable V) (hV' : Measurable V')
    {p t r : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (hr : 0 < r)
    (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ)
    (hj : Integrable (fun ω => ‖V' ω - V ω‖ ^ 2) μ) :
    let ν := normal n t
    let η := normal m r
    let ρ := ((μ.prod ν).prod η).map (fun z => (X' z.1.1 + z.1.2, V' z.1.1 + z.2))
    klDiv ρ ((normal n (p+t)).prod ρ.snd) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) ((normal n p).prod (μ.map V)) +
        ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) +
        ENNReal.ofReal ((∫ ω, ‖V' ω - V ω‖ ^ 2 ∂μ) / (2*r)) := by
  intro ν η ρ
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let R := ((μ.map V).prod η).map (fun z => z.1 + z.2)
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := (mix_law (n := n) 1 hp ht.le).map_eq
  have hm : mix (n := n) 1 = (fun z => z.1 + z.2) := by funext z; simp [mix]
  simp only [hm, one_pow, one_mul] at h
  refine (replace_side ρ (normal n (p+t)) R).trans ?_
  rw [← h]
  exact blocks μ (normal n p) (μ.map V) hX hX' hV hV' ht hr hi hj

end MovingSide

section Matrix

variable {E F Ω A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Ω] [MeasurableSpace A]

/-- Apply the noise factor L to a standard Gaussian. This gives
covariance L Lᵀ in Euclidean coordinates. -/
def noise (L : E ≃L[ℝ] F) := (stdGaussian E).map L

instance noise_probability (L : E ≃L[ℝ] F) : IsProbabilityMeasure (noise L) :=
  (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).mpr inferInstance

/-- The translation is charged in the original standard-normal coordinates. -/
theorem coupled_matrix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Measure A) [IsProbabilityMeasure Q] (L : E ≃L[ℝ] F)
    {X : Ω → A} {D : Ω → F} (hX : Measurable X) (hD : Measurable D)
    (hi : Integrable (fun ω => ‖L.symm (D ω)‖ ^ 2) μ) :
    klDiv ((μ.prod (noise L)).map (fun z => (X z.1,D z.1 + z.2)))
      (Q.prod (noise L)) ≤ klDiv (μ.map X) Q +
        ENNReal.ofReal ((∫ ω, ‖L.symm (D ω)‖ ^ 2 ∂μ) / 2) := by
  have hd := L.symm.continuous.measurable.comp hD
  have hm : Measurable (Prod.map (id : A → A) L) := measurable_id.prodMap L.continuous.measurable
  have h := (klDiv_map_le _ _ hm).trans (coupled μ Q hX hd hi)
  have he (P : Measure A) [IsProbabilityMeasure P] :
      (P.prod (stdGaussian E)).map (Prod.map id L) = P.prod (noise L) := by
    have hh := Measure.map_prod_map P (stdGaussian E) measurable_id L.continuous.measurable
    rw [Measure.map_id] at hh
    exact hh.symm
  have hp := Measure.map_prod_map μ (stdGaussian E) measurable_id L.continuous.measurable
  rw [Measure.map_id] at hp
  rw [he, Measure.map_map hm (by fun_prop)] at h
  rw [show μ.prod (noise L) = _ from hp, Measure.map_map (by fun_prop)
    (measurable_id.prodMap L.continuous.measurable)]
  simpa only [Function.comp_def, Prod.map, id_eq, map_add, ContinuousLinearEquiv.apply_symm_apply]
    using h

/-- Relative entropy comparison with a matrix noise factor. -/
theorem matrix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Measure F) [IsProbabilityMeasure Q] (L : E ≃L[ℝ] F)
    {X X' : Ω → F} (hX : Measurable X) (hX' : Measurable X')
    (hi : Integrable (fun ω => ‖L.symm (X' ω - X ω)‖ ^ 2) μ) :
    klDiv (((μ.map X').prod (noise L)).map (fun z => z.1 + z.2))
      ((Q.prod (noise L)).map (fun z => z.1 + z.2)) ≤
      klDiv (μ.map X) Q + ENNReal.ofReal ((∫ ω, ‖L.symm (X' ω - X ω)‖ ^ 2 ∂μ) / 2) := by
  have hm : Measurable (fun z : F × F => z.1 + z.2) := by fun_prop
  have h := (klDiv_map_le _ _ hm).trans (coupled_matrix μ Q L hX (hX'.sub hX) hi)
  have he := Measure.map_prod_map μ (noise L) hX' measurable_id
  rw [Measure.map_id] at he
  rw [he, Measure.map_map hm (by fun_prop)]
  rw [Measure.map_map hm (by fun_prop)] at h
  simpa only [Function.comp_def, Prod.map, id_eq, Pi.sub_apply, ← add_assoc,
    add_sub_cancel] using h

/-- Joint relative entropy comparison for a matrix noise factor and
a retained label. -/
theorem joint_matrix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Measure F) [IsProbabilityMeasure Q] (R : Measure A) [IsProbabilityMeasure R]
    (L : E ≃L[ℝ] F) {X X' : Ω → F} {V : Ω → A}
    (hX : Measurable X) (hX' : Measurable X') (hV : Measurable V)
    (hi : Integrable (fun ω => ‖L.symm (X' ω - X ω)‖ ^ 2) μ) :
    klDiv (observation μ X' V (noise L))
      (((Q.prod (noise L)).map (fun z => z.1 + z.2)).prod R) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) (Q.prod R) +
        ENNReal.ofReal ((∫ ω, ‖L.symm (X' ω - X ω)‖ ^ 2 ∂μ) / 2) := by
  have hm : Measurable (fun z : (F × A) × F => (z.1.1 + z.2,z.1.2)) := by fun_prop
  have h := (klDiv_map_le _ _ hm).trans
    (coupled_matrix μ (Q.prod R) L (hX.prodMk hV) (hX'.sub hX) hi)
  rw [add_reference, Measure.map_map hm (by fun_prop)] at h
  simpa only [observation, Function.comp_def, Pi.sub_apply, ← add_assoc, add_sub_cancel] using h

/-- Information continuation with a matrix noise factor. -/
theorem matrix_information [StandardBorelSpace A] [Nonempty A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : E ≃L[ℝ] F)
    {X X' : Ω → F} {V : Ω → A}
    (hX : Measurable X) (hX' : Measurable X') (hV : Measurable V)
    (hi : Integrable (fun ω => ‖L.symm (X' ω - X ω)‖ ^ 2) μ) :
    let ρ := observation μ X' V (noise L)
    klDiv ρ (ρ.fst.prod ρ.snd) ≤
      klDiv (μ.map (fun ω => (X ω,V ω))) ((μ.map X).prod (μ.map V)) +
        ENNReal.ofReal ((∫ ω, ‖L.symm (X' ω - X ω)‖ ^ 2 ∂μ) / 2) := by
  intro ρ
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Q := ((μ.map X).prod (noise L)).map (fun z => z.1 + z.2)
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine (information_le ρ Q).trans ?_
  rw [show ρ.snd = μ.map V from observation_snd μ hX' hV (noise L)]
  exact joint_matrix μ _ _ L hX hX' hV hi

end Matrix

section ConditionalInformation

variable {F A B Ω : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]

/-- Add noise to the second of three observations. -/
private def add_middle (z : ((B × F) × A) × F) := ((z.1.1.1,z.1.1.2 + z.2),z.1.2)

private theorem add_middle_measurable :
    Measurable (add_middle (B := B) (F := F) (A := A)) := by
  unfold add_middle
  fun_prop

/-- Under conditional independence of the third observation from the
second, adding noise to the second preserves that independence. -/
private theorem conditional_reference (P : Measure (B × F)) [IsProbabilityMeasure P]
    (κ : Kernel B A) [IsMarkovKernel κ] (ν : Measure F) [IsProbabilityMeasure ν] :
    ((P ⊗ₘ Kernel.prodMkRight F κ).prod ν).map add_middle =
      ((P.prod ν).map (fun z => (z.1.1,z.1.2 + z.2))) ⊗ₘ Kernel.prodMkRight F κ := by
  have hm : Measurable (fun z : (B × F) × F => (z.1.1,z.1.2 + z.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply add_middle_measurable hs, Measure.prod_apply
    (hs.preimage add_middle_measurable),
    Measure.lintegral_compProd (measurable_measure_prodMk_left
      (hs.preimage add_middle_measurable)), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hm,
    lintegral_prod _ (by exact ((Kernel.measurable_kernel_prodMk_left hs).comp hm).aemeasurable)]
  refine lintegral_congr fun p => ?_
  have h : Measurable (fun z : A × F => ((p.1,p.2 + z.2),z.1)) := by fun_prop
  have he := Measure.prod_apply (μ := κ p.1) (ν := ν) (hs.preimage h)
  have he' := Measure.prod_apply_symm (μ := κ p.1) (ν := ν) (hs.preimage h)
  exact he.symm.trans he'

variable [StandardBorelSpace A] [Nonempty A]

omit [NormedAddCommGroup F] [BorelSpace F] [SecondCountableTopology F] in
/-- Removing the mismatch in the reference marginal reduces divergence. -/
theorem marginal_le (ρ : Measure ((B × F) × A)) [IsProbabilityMeasure ρ]
    (P : Measure (B × F)) [IsProbabilityMeasure P]
    (κ : Kernel B A) [IsMarkovKernel κ] :
    klDiv ρ (ρ.fst ⊗ₘ Kernel.prodMkRight F κ) ≤ klDiv ρ (P ⊗ₘ Kernel.prodMkRight F κ) := by
  have h := klDiv_compProd_eq_add ρ.fst P ρ.condKernel (Kernel.prodMkRight F κ)
  rw [ρ.disintegrate ρ.condKernel] at h
  rw [h]
  exact le_add_self

/-- Conditional mutual information of X and V given U. The comparison
law keeps (U,X) and draws V from its conditional law given U alone. -/
def conditionalInfo (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → B) (X : Ω → F) (V : Ω → A) :=
  klDiv (μ.map (fun ω => ((U ω,X ω),V ω)))
    ((μ.map (fun ω => (U ω,X ω))) ⊗ₘ Kernel.prodMkRight F (condDistrib V U μ))

private theorem conditional_postprocess (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure F) [IsProbabilityMeasure ν] {U : Ω → B} {V : Ω → A}
    {X X' : Ω → F} (hU : Measurable U) (hV : Measurable V) (hX : Measurable X)
    (hX' : Measurable X') :
    conditionalInfo (μ.prod ν) (U ∘ Prod.fst) (fun z => X' z.1 + z.2) (V ∘ Prod.fst) ≤
      klDiv ((μ.prod ν).map (fun z => (((U z.1,X z.1),V z.1),X' z.1 - X z.1 + z.2)))
        (((μ.map (fun ω => (U ω,X ω))) ⊗ₘ Kernel.prodMkRight F (condDistrib V U μ)).prod ν) := by
  let P := μ.map (fun ω => (U ω,X ω))
  let κ := condDistrib V U μ
  let ρ := (μ.prod ν).map (fun z => ((U z.1,X' z.1 + z.2),V z.1))
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hX).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let P' := (P.prod ν).map (fun z => (z.1.1,z.1.2 + z.2))
  let : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have he : condDistrib (V ∘ Prod.fst) (U ∘ Prod.fst) (μ.prod ν) = κ := by
    unfold κ condDistrib
    have h : (μ.prod ν).map (fun z => ((U ∘ Prod.fst) z,(V ∘ Prod.fst) z)) =
        μ.map (fun ω => (U ω,V ω)) := by
      change (μ.prod ν).map ((fun ω => (U ω,V ω)) ∘ Prod.fst) = _
      rw [← Measure.map_map (hU.prodMk hV) measurable_fst, ← Measure.fst, Measure.fst_prod]
    simp only [h]
  unfold conditionalInfo
  rw [he]
  have hf : ρ.fst = (μ.prod ν).map (fun z => ((U ∘ Prod.fst) z,X' z.1 + z.2)) :=
    Measure.fst_map_prodMk (by fun_prop) (by fun_prop)
  rw [← hf]
  refine (marginal_le ρ P' κ).trans ?_
  let σ := (μ.prod ν).map (fun z => (((U z.1,X z.1),V z.1),X' z.1 - X z.1 + z.2))
  have hi := klDiv_map_le σ ((P ⊗ₘ Kernel.prodMkRight F κ).prod ν) add_middle_measurable
  have hh : σ.map add_middle = ρ := by
    unfold σ ρ
    rw [Measure.map_map add_middle_measurable (by fun_prop)]
    simp only [Function.comp_def, add_middle, ← add_assoc, add_sub_cancel]
  rw [hh, conditional_reference] at hi
  exact hi

/-- Information continuation with arbitrary extra conditioning.
All laws and conditional distributions refer to the displayed experiment. -/
theorem conditional_information (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {U : Ω → B} {V : Ω → A} {X X' : Ω → Space n}
    (hU : Measurable U) (hV : Measurable V) (hX : Measurable X) (hX' : Measurable X')
    {t : ℝ} (ht : 0 < t) (hi : Integrable (fun ω => ‖X' ω - X ω‖ ^ 2) μ) :
    conditionalInfo (μ.prod (GaussianInputs.normal n t)) (U ∘ Prod.fst)
      (fun z => X' z.1 + z.2) (V ∘ Prod.fst) ≤ conditionalInfo μ U X V +
        ENNReal.ofReal ((∫ ω, ‖X' ω - X ω‖ ^ 2 ∂μ) / (2*t)) := by
  let P := μ.map (fun ω => (U ω,X ω))
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hX).aemeasurable).mpr inferInstance
  let Q := P ⊗ₘ Kernel.prodMkRight (Space n) (condDistrib V U μ)
  refine (conditional_postprocess μ _ hU hV hX hX').trans ?_
  exact coupled_normal μ Q ((hU.prodMk hX).prodMk hV) (hX'.sub hX) ht hi

/-- Conditional information continuation with matrix noise. -/
theorem conditional_matrix_information {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ F] (μ : Measure Ω) [IsProbabilityMeasure μ] (L : E ≃L[ℝ] F)
    {U : Ω → B} {V : Ω → A} {X X' : Ω → F}
    (hU : Measurable U) (hV : Measurable V) (hX : Measurable X) (hX' : Measurable X')
    (hi : Integrable (fun ω => ‖L.symm (X' ω - X ω)‖ ^ 2) μ) :
    conditionalInfo (μ.prod (noise L)) (U ∘ Prod.fst)
      (fun z => X' z.1 + z.2) (V ∘ Prod.fst) ≤ conditionalInfo μ U X V +
        ENNReal.ofReal ((∫ ω, ‖L.symm (X' ω - X ω)‖ ^ 2 ∂μ) / 2) := by
  let P := μ.map (fun ω => (U ω,X ω))
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hX).aemeasurable).mpr inferInstance
  let Q := P ⊗ₘ Kernel.prodMkRight F (condDistrib V U μ)
  refine (conditional_postprocess μ _ hU hV hX hX').trans ?_
  exact coupled_matrix μ Q L ((hU.prodMk hX).prodMk hV) (hX'.sub hX) hi

end ConditionalInformation

end Six.HeatShift
