import Six.AnglePrice
import Letters.OutputDivergence
import Letters.ChannelInfo

/-! A rotation loss for dependent coordinates. Project onto all paired
coordinates whose high variance lies below the cutoff. Changing the
Gaussian reference on this entire projection counts them in one step. -/
noncomputable section
namespace Six.AngleGeometry
open MeasureTheory ProbabilityTheory InformationTheory Real Letters
open AnglePrice
open scoped ENNReal RealInnerProductSpace

section Observations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Multiply an input by a, then add a fresh Gaussian of variance t. -/
def heat (μ : Measure E) (a t : ℝ) :=
  (μ.prod (stdGaussian E)).map (fun q => a • q.1 + √t • q.2)

/-- The high block observed at the pilot heat, normalized by its
reference standard deviation and observed again at heat two. -/
def observation (μ : Measure E) (P θ : ℝ) :=
  heat (heat μ 1 θ) (√(P+θ))⁻¹ 2

def loss (μ : Measure E) (P θ : ℝ) :=
  2 * (klDiv (observation μ P θ) (GaussianList.gaussian E 3)).toReal

instance heat_probability (μ : Measure E) [IsProbabilityMeasure μ] (a t : ℝ) :
    IsProbabilityMeasure (heat μ a t) :=
  (Measure.isProbabilityMeasure_map_iff (show Measurable
    (fun q : E × E => a • q.1 + √t • q.2) by fun_prop).aemeasurable).mpr inferInstance

variable {μ : Measure E} [IsProbabilityMeasure μ]

def energy (μ : Measure E) := ∫ x, ‖x‖^2 ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
lemma scaled_integrable (hμ : Integrable (fun x => ‖x‖^2) μ) (a : ℝ) :
    Integrable (fun x => ‖a • x‖^2) μ := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact hμ.const_mul (a^2)

lemma heat_energy (hμ : Integrable (fun x => ‖x‖^2) μ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => ‖x‖^2) (heat μ a t) ∧
    energy (heat μ a t) = a^2*energy μ + t*(Module.finrank ℝ E : ℝ) := by
  have hn : Integrable (fun y : E => ‖y‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have hx := scaled_integrable hμ a
  have hy := scaled_integrable hn (√t)
  have ex := ((memLp_two_iff_integrable_sq_norm
    (measurable_id.const_smul a).aestronglyMeasurable).mpr hx).integrable (by norm_num)
  have ey := ((memLp_two_iff_integrable_sq_norm
    (measurable_id.const_smul (√t)).aestronglyMeasurable).mpr hy).integrable (by norm_num)
  have hc : Integrable (fun q => ⟪a • q.1, √t • q.2⟫) (μ.prod (stdGaussian E)) :=
    ex.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y⟩ ey
  have hz : (∫ q, ⟪a • q.1, √t • q.2⟫ ∂μ.prod (stdGaussian E)) =
      ⟪∫ x, a • x ∂μ, ∫ y, √t • y ∂stdGaussian E⟫ :=
    integral_prod_bilin (innerSL ℝ) ex ey
  rw [integral_smul (√t), integral_id_stdGaussian, smul_zero, inner_zero_right] at hz
  have hm : Measurable (fun q : E × E => a • q.1 + √t • q.2) := by fun_prop
  unfold energy heat
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable,
    integral_map hm.aemeasurable (by fun_prop)]
  simp only [Function.comp_def, norm_add_sq_real]
  have hi := (hx.comp_fst (stdGaussian E)).fun_add (hc.const_mul 2)
  refine ⟨hi.fun_add (hy.comp_snd μ), ?_⟩
  rw [integral_add hi (hy.comp_snd μ), integral_add (hx.comp_fst _) (hc.const_mul 2),
    integral_const_mul, hz, integral_fun_fst (fun x => ‖a • x‖^2),
    integral_fun_snd (fun y => ‖√t • y‖^2)]
  simp only [probReal_univ, one_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    sq_sqrt ht, integral_const_mul, MarkFisher.second, mul_zero, add_zero]

lemma kl_heat (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ)
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) :
    klDiv (heat μ a t) (GaussianList.gaussian E B) =
      klDiv (heat μ (a/√t) 1) (GaussianList.gaussian E (B/t)) := by
  have hs := (sqrt_pos.mpr ht).ne'
  let e : E ≃ᵐ E :=
    ⟨⟨fun y => √t • y, fun y => (√t)⁻¹ • y,
      fun y => inv_smul_smul₀ hs y, fun y => smul_inv_smul₀ hs y⟩,
      measurable_id.const_smul _, measurable_id.const_smul _⟩
  have hg : (GaussianList.gaussian E (B/t)).map e = GaussianList.gaussian E B := by
    rw [GaussianList.gaussian_eq_map _ (div_pos hB ht), GaussianList.gaussian_eq_map _ hB,
      Measure.map_map e.measurable (show Measurable (fun y : E => √(B/t) • y) by fun_prop)]
    congr 1
    funext y
    change √t • (√(B/t) • y) = √B • y
    rw [smul_smul, sqrt_div hB.le, mul_div_cancel₀ _ hs]
  let : IsProbabilityMeasure (GaussianList.gaussian E (B/t)) :=
    GaussianList.gaussian_probability (div_pos hB ht)
  rw [Channel.kl_rearrange (heat μ (a/√t) 1) _ e, hg]
  have hm : Measurable (fun q : E × E => (a/√t) • q.1 + √(1:ℝ) • q.2) := by fun_prop
  unfold heat
  rw [Measure.map_map e.measurable hm]
  congr 2
  funext q
  change _ = √t • ((a/√t) • q.1 + √(1:ℝ) • q.2)
  rw [sqrt_one, one_smul, smul_add, smul_smul, mul_div_cancel₀ _ hs]

lemma kl_unit (hμ : Integrable (fun x => ‖x‖^2) μ) (a : ℝ) {B : ℝ} (hB : 0 < B) :
    klDiv (heat μ a 1) (GaussianList.gaussian E B) ≠ ∞ ∧
    (klDiv (heat μ a 1) (GaussianList.gaussian E B)).toReal =
      energy (heat μ a 1) / (2*B) +
      (Module.finrank ℝ E : ℝ)/2*log (2*Real.pi*B) -
      Smoothed.entropy μ (fun y => a • y) := by
  have hm : Measurable (fun y : E => a • y) := by fun_prop
  simpa only [energy, heat, sqrt_one, one_smul] using
    OutputDivergence.divergence hm (scaled_integrable hμ a) hB

theorem finite (hμ : Integrable (fun x => ‖x‖^2) μ) (P : ℝ) {θ : ℝ} (ht : 0 ≤ θ) :
    klDiv (observation μ P θ) (GaussianList.gaussian E 3) ≠ ∞ := by
  rw [observation, kl_heat _ _ (by norm_num) (by norm_num)]
  exact (kl_unit (heat_energy hμ 1 ht).1 _ (by norm_num)).1

/-- An energy deficit over a whole block costs at least the sum of
the scalar penalties, without any coordinate independence. -/
lemma deficit (hμ : Integrable (fun x => ‖x‖^2) μ) {a : ℝ}
    (hm : energy (heat μ a 1) ≤ 5/4*(Module.finrank ℝ E : ℝ)) :
    (Module.finrank ℝ E : ℝ)*cost ≤
      2 * (klDiv (heat μ a 1) (GaussianList.gaussian E (3/2))).toReal := by
  have h := ENNReal.toReal_nonneg
    (a := klDiv (heat μ a 1) (GaussianList.gaussian E (5/4)))
  have he : log (2*Real.pi*(5/4)) = log (2*Real.pi*(3/2)) + log (5/6) := by
    rw [← log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  rw [(kl_unit hμ a (by norm_num : (0:ℝ) < 5/4)).2, he] at h
  rw [(kl_unit hμ a (by norm_num : (0:ℝ) < 3/2)).2]
  unfold cost
  linear_combination 2 * h + 2/15 * hm

theorem loss_lower (hμ : Integrable (fun x => ‖x‖^2) μ)
    {P θ : ℝ} (hp : 0 < P+θ) (ht : 0 ≤ θ)
    (hx : 2*(energy μ + θ*(Module.finrank ℝ E : ℝ)) ≤
      (P+θ)*(Module.finrank ℝ E : ℝ)) :
    (Module.finrank ℝ E : ℝ)*cost ≤ loss μ P θ := by
  obtain ⟨hv, hv'⟩ := heat_energy hμ 1 ht
  rw [loss, observation, kl_heat _ _ (by norm_num) (by norm_num)]
  apply deficit hv
  rw [(heat_energy hv _ zero_le_one).2, hv', div_pow, inv_pow, sq_sqrt hp.le,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  linarith only [hx]

end Observations
section Coordinates

universe u
variable {ι : Type u} [Fintype ι]
abbrev V (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def project (S : Finset ι) (x : V ι) : V S := WithLp.toLp 2 (fun i : S => x i)

theorem project_normal (S : Finset ι) :
    MeasurePreserving (project S) (stdGaussian (V ι)) (stdGaussian (V S)) := by
  classical
  have h (I : Type u) [Fintype I] :
      MeasurePreserving (@WithLp.toLp 2 (I → ℝ))
        (Measure.pi (fun _ : I => gaussianReal 0 1)) (stdGaussian (V I)) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hm := (h ι).symm (MeasurableEquiv.toLp 2 _)
  have hh : MeasurePreserving (fun x : ι → ℝ => fun i : S => x i)
      (Measure.pi (fun _ : ι => gaussianReal 0 1))
      (Measure.pi (fun _ : S => gaussianReal 0 1)) := by
    refine ⟨Measurable.of_eval (fun i => measurable_pi_apply i.val), ?_⟩
    have hu := iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => aemeasurable_id)
    have hi := hu.restrict S
    have he := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)
    exact he.trans (congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i.val).map_eq))
  exact (h S).comp (hh.comp hm)

lemma project_gaussian (S : Finset ι) :
    (GaussianList.gaussian (V ι) 3).map (project S) = GaussianList.gaussian (V S) 3 := by
  have hm := (project_normal S).measurable
  rw [GaussianList.gaussian_eq_map _ (by norm_num), GaussianList.gaussian_eq_map _ (by norm_num),
    Measure.map_map hm (by fun_prop), ← (project_normal S).map_eq,
    Measure.map_map (by fun_prop) hm]
  rfl

variable {μ : Measure (V ι)} [IsProbabilityMeasure μ]

lemma project_heat (S : Finset ι) (μ : Measure (V ι)) (a t : ℝ) :
    (heat μ a t).map (project S) = heat (μ.map (project S)) a t := by
  have hm := (project_normal S).measurable
  unfold heat
  rw [Measure.map_map hm (by fun_prop), ← (project_normal S).map_eq,
    Measure.map_prod_map _ _ hm hm, Measure.map_map (by fun_prop) (hm.prodMap hm)]
  rfl

lemma project_observation (S : Finset ι) (μ : Measure (V ι)) (P θ : ℝ) :
    (observation μ P θ).map (project S) = observation (μ.map (project S)) P θ := by
  rw [observation, project_heat, project_heat]
  rfl

lemma project_loss (S : Finset ι) (hμ : Integrable (fun x => ‖x‖^2) μ)
    (P : ℝ) {θ : ℝ} (ht : 0 ≤ θ) :
    loss (μ.map (project S)) P θ ≤ loss μ P θ := by
  let : IsProbabilityMeasure (GaussianList.gaussian (V ι) 3) :=
    GaussianList.gaussian_probability (by norm_num)
  let : IsProbabilityMeasure (observation μ P θ) := by unfold observation; infer_instance
  have hh := klDiv_map_le (observation μ P θ) (GaussianList.gaussian (V ι) 3)
    (project_normal S).measurable
  rw [project_gaussian, project_observation] at hh
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (finite hμ P ht) hh) (by norm_num)

def coordinate (μ : Measure (V ι)) (i : ι) := ∫ x, (x i)^2 ∂μ

omit [IsProbabilityMeasure μ] in
lemma coordinate_integrable (hμ : Integrable (fun x => ‖x‖^2) μ) (i : ι) :
    Integrable (fun x => (x i)^2) μ := by
  refine hμ.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ _)

omit [IsProbabilityMeasure μ] in
lemma projected_energy (S : Finset ι) (hμ : Integrable (fun x => ‖x‖^2) μ) :
    Integrable (fun x => ‖x‖^2) (μ.map (project S)) ∧
    energy (μ.map (project S)) = ∑ i ∈ S, coordinate μ i := by
  have hm := (project_normal S).measurable
  have he (x : V ι) : ‖project S x‖^2 = ∑ i ∈ S, (x i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_attach S (fun i => (x i)^2)]
    rfl
  unfold energy coordinate
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable, integral_map hm.aemeasurable (by fun_prop)]
  simp only [Function.comp_def, he]
  exact ⟨integrable_finsetSum _ (fun i _ => coordinate_integrable hμ i),
    integral_finsetSum _ (fun i _ => coordinate_integrable hμ i)⟩

/-- The selected coordinates may be dependent. The data-processing step
uses a single projection onto their whole span. -/
theorem count (S : Finset ι) (hμ : Integrable (fun x => ‖x‖^2) μ)
    {g P θ : ℝ} (hg : 0 < g) (ht : 0 ≤ θ) (hp : 2+g*θ ≤ g*P)
    (hlow : ∀ i ∈ S, g*coordinate μ i ≤ 1) :
    (S.card : ℝ)*cost ≤ loss μ P θ := by
  let : IsProbabilityMeasure (μ.map (project S)) :=
    (Measure.isProbabilityMeasure_map_iff (project_normal S).measurable.aemeasurable).mpr inferInstance
  have hP : 0 < P := pos_of_mul_pos_right (by linarith [mul_nonneg hg.le ht] : 0 < g*P) hg.le
  obtain ⟨hi,he⟩ := projected_energy S hμ
  have hn : Module.finrank ℝ (V S) = S.card := by simp [V]
  have hx : g*energy (μ.map (project S)) ≤ (S.card:ℝ) := by
    rw [he, Finset.mul_sum]
    simpa using Finset.sum_le_sum hlow
  apply le_trans _ (project_loss S hμ P ht)
  rw [← hn]
  apply loss_lower hi (by positivity) ht
  rw [hn]
  apply (mul_le_mul_iff_right₀ hg).mp
  linarith only [hx, mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (S.card:ℝ))]

def weight (S : Finset ι) (c : ι → ℝ) := ∑ i ∈ S, (c i)^2

def change (S : Finset ι) (c v : ι → ℝ) (μ : Measure (V ι)) :=
  ∑ i ∈ S, (c i)^2*(coordinate μ i-v i)

/-- The high and low coordinate energies are on opposite sides of the
spectral cutoff. The angle estimate uses only their order and the actual
divergence of the noisy high coordinates. -/
theorem geometry_angle (S : Finset ι) (c v : ι → ℝ)
    (hμ : Integrable (fun x => ‖x‖^2) μ) {g P θ : ℝ} (hg : 0 < g)
    (ht : 0 ≤ θ) (hp : 2+g*θ ≤ g*P)
    (hc : ∀ i ∈ S, (c i)^2 ≤ 1) (ha : ∀ i ∈ S, 1/2 ≤ g*coordinate μ i)
    (hb : ∀ i ∈ S, g*v i ≤ 1/2) :
    0 ≤ change S c v μ ∧ (weight S c - loss μ P θ/cost)/2 ≤ g*change S c v μ := by
  classical
  let T := S.filter (fun i => g*coordinate μ i ≤ 1)
  have hlo : (T.card : ℝ) ≤ loss μ P θ/cost :=
    (le_div_iff₀ cost_pos).mpr (count T hμ hg ht hp (fun _ h => (Finset.mem_filter.mp h).2))
  have hnonneg (i) (hi : i ∈ S) : 0 ≤ (c i)^2*(coordinate μ i-v i) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_of_mul_le_mul_left ((hb i hi).trans (ha i hi)) hg))
  refine ⟨Finset.sum_nonneg hnonneg, ?_⟩
  have he (i) (hi : i ∈ S) :
      (c i)^2 ≤ 2*g*((c i)^2*(coordinate μ i-v i)) +
        if g*coordinate μ i ≤ 1 then 1 else 0 := by
    split_ifs with h
    · linarith only [hc i hi, mul_nonneg (by positivity : 0 ≤ 2*g) (hnonneg i hi)]
    · have h1 : 1 ≤ 2*g*(coordinate μ i-v i) := by linarith only [hb i hi,h]
      linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (c i))]
  have hh := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hh
  unfold weight change
  unfold T at hlo
  linarith only [hh,hlo]

omit [IsProbabilityMeasure μ] in
theorem loss_le_of_map {Ω : Type*} [MeasurableSpace Ω] {ρ σ : Measure Ω}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] {P θ : ℝ} {f : Ω → V ι}
    (hf : Measurable f) (hρ : ρ.map f = observation μ P θ)
    (hσ : σ.map f = GaussianList.gaussian (V ι) 3) (hk : klDiv ρ σ ≠ ∞) :
    loss μ P θ ≤ 2*(klDiv ρ σ).toReal := by
  have h := klDiv_map_le ρ σ hf
  rw [hρ,hσ] at h
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hk h) (by norm_num)

end Coordinates
end Six.AngleGeometry
