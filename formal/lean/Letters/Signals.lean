import Letters.IndexRate
import Letters.MarkFisher
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The transmitted vectors in the marked phase. We retain the common
Gaussian vector until the receiver subtracts it. The sign of the first
cross coefficient enters twice and cancels. -/
noncomputable section

namespace Letters.Signals
open Real MeasureTheory ProbabilityTheory GaussianList Receiver Ensemble Readout
open Filter Comparison Scaling Detection Separation IndexRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ X₁ : Ω → E} {a b p q v g σ : ℝ}

theorem scaled (hx : HasLaw X₀ (stdGaussian E) μ) (ha : 0 < a) :
    HasLaw (fun ω => √a • X₀ ω) (gaussian E a) μ := by
  have hh : HasLaw (fun z : E => √a • z) (gaussian E a) (stdGaussian E) :=
    ⟨(measurable_id.const_smul _).aemeasurable, (gaussian_eq_map E ha).symm⟩
  exact hh.fun_comp hx

theorem combine [IsProbabilityMeasure μ]
    (ha : 0 < a) (hb : 0 < b)
    (hx : HasLaw X₀ (gaussian E a) μ) (hy : HasLaw X₁ (gaussian E b) μ)
    (hi : IndepFun X₀ X₁ μ) :
    HasLaw (fun ω => X₀ ω + X₁ ω) (gaussian E (a+b)) μ := by
  have hm := hx.aemeasurable.add hy.aemeasurable
  let : IsProbabilityMeasure (gaussian E (a+b)) := gaussian_probability (add_pos ha hb)
  let : IsProbabilityMeasure (μ.map (fun ω => X₀ ω + X₁ ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  rw [hi.charFun_map_fun_add_eq_mul hx.aemeasurable hy.aemeasurable, hx.map_eq, hy.map_eq]
  funext t
  rw [Pi.mul_apply, charFun_gaussian ha, charFun_gaussian hb,
    charFun_gaussian (add_pos ha hb), ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem power (ha : 0 < a) (hx : HasLaw X₀ (gaussian E a) μ) :
    (∫ ω, ‖X₀ ω‖^2 ∂μ) = a * (Module.finrank ℝ E : ℝ) := by
  have hm : Measurable (fun z : E => ‖z‖^2) := by fun_prop
  refine (hx.integral_comp hm.aestronglyMeasurable).trans ?_
  have hs : Measurable (fun z : E => √a • z) := measurable_id.const_smul _
  rw [gaussian_eq_map E ha, integral_map hs.aemeasurable
    hm.aestronglyMeasurable]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt ha.le]
  rw [integral_const_mul, MarkFisher.second]

abbrev Trial (ι E : Type*) := E × Sample ι E

def experiment (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure (Trial ι E) :=
  (stdGaussian E).prod (law ι E)

variable {ι : Type*}

def common (p v : ℝ) (ω : Trial ι E) := √(p-v) • ω.1
def first (p v : ℝ) (ω : Trial ι E) := common p v ω + √v • X privateSlot ω.2
def second (σ q : ℝ) (j : ι) (ω : Trial ι E) := (σ * √q) • X (entry j) ω.2
def received (p v σ g q : ℝ) (j : ι) (ω : Trial ι E) :=
  first p v ω + (σ * √g) • second σ q j ω + X noiseSlot ω.2

def cleaned (p v σ g q : ℝ) (j : ι) (ω : Trial ι E) :=
  (1 / √v) • (received p v σ g q j ω - common p v ω)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cancellation {s : ℝ} (hv : 0 < v) (hσ : σ^2 = 1) (hg : 0 < g) (hq : 0 < q)
    (hs : 0 < s) (he : v = g*q / s^2) (j : ι) (ω : Trial ι E) :
    cleaned p v σ g q j ω = X privateSlot ω.2 + offset s (1 / √v) j ω.2 := by
  have hv' : 0 < √v := sqrt_pos.2 hv
  have h : (1 / √v) * ((σ * √g) * (σ * √q)) = s := by
    have hu : √v = √g * √q / s := by
      rw [he,sqrt_div (by positivity),sqrt_mul hg.le,sqrt_sq hs.le]
    rw [hu]
    have hg' := sqrt_pos.2 hg
    have hq' := sqrt_pos.2 hq
    field_simp
    nlinarith
  unfold cleaned received first second offset
  rw [smul_smul, add_sub_right_comm, add_sub_right_comm, add_sub_cancel_left,
    smul_add, smul_add, smul_smul, smul_smul, h, one_div, inv_mul_cancel₀ hv'.ne', one_smul,
    add_assoc]

variable [Fintype ι]

theorem first_law (hv : 0 < v) (hp : v < p) :
    HasLaw (first (ι := ι) p v) (gaussian E p) (experiment ι E) := by
  have hx : HasLaw Prod.fst (stdGaussian E) (experiment ι E) :=
    measurePreserving_fst.hasLaw
  have hy : HasLaw (fun ω : Trial ι E => X privateSlot ω.2) (stdGaussian E)
      (experiment ι E) :=
    (X_law privateSlot).fun_comp measurePreserving_snd.hasLaw
  have hi : IndepFun (common p v) (fun ω : Trial ι E => √v • X privateSlot ω.2)
      (experiment ι E) :=
    indepFun_prod (measurable_id.const_smul _) ((measurable_X privateSlot).const_smul _)
  let : IsProbabilityMeasure (experiment ι E) := by unfold experiment; infer_instance
  have hh := combine (sub_pos.mpr hp) hv (scaled hx (sub_pos.mpr hp)) (scaled hy hv) hi
  rw [sub_add_cancel] at hh
  exact hh

/-- Each power is exact even at a fixed index. The list is still random. -/
theorem powers (hv : 0 < v) (hp : v < p) (hq : 0 < q) (hσ : σ^2 = 1) (j : ι) :
    (∫ ω, ‖first p v ω‖^2 ∂experiment ι E) = p * (Module.finrank ℝ E : ℝ) ∧
    (∫ ω, ‖second σ q j ω‖^2 ∂experiment ι E) = q * (Module.finrank ℝ E : ℝ) := by
  refine ⟨power (hv.trans hp) (first_law hv hp), ?_⟩
  have hy : HasLaw (fun ω : Trial ι E => X (entry j) ω.2) (stdGaussian E)
      (experiment ι E) :=
    (X_law (entry j)).fun_comp measurePreserving_snd.hasLaw
  have hh := power hq (scaled hy hq)
  simpa only [second,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hσ,one_mul] using hh

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

def read (e : E) (x b p v σ g q : ℝ) (j : ι) (ω : Trial ι E) : Observation ι E :=
  ((sideData e x b ω.2).1,(sideData e x b ω.2).2,cleaned p v σ g q j ω)

/-- The joint law of the uniform message and the receiver data is precisely
the one used to compute the information term. -/
theorem read_law [Nonempty ι] {s : ℝ} (hv : 0 < v) (hσ : σ^2 = 1) (hg : 0 < g) (hq : 0 < q)
    (hs : 0 < s) (he : v = g*q / s^2) (e : E) (x b p : ℝ) :
    ((Fano.uniform ι).prod (experiment ι E)).map
      (fun z => (z.1, read e x b p v σ g q z.1 z.2)) = joint ι e x b s (1 / √v) := by
  let : IsProbabilityMeasure (experiment ι E) := by unfold experiment; infer_instance
  have hm : MeasurePreserving (Prod.map (id : ι → ι) (Prod.snd : Trial ι E → Sample ι E))
      ((Fano.uniform ι).prod (experiment ι E)) ((Fano.uniform ι).prod (law ι E)) :=
    (MeasurePreserving.id _).prod measurePreserving_snd
  let f := fun z : ι × Sample ι E => (z.1, observe e x b s (1 / √v) z.1 z.2)
  have hf : Measurable f := measurable_fst.prodMk (observation_map _ _ _ _ _)
  have hfun : (fun z : ι × Trial ι E => (z.1, read e x b p v σ g q z.1 z.2)) =
      f ∘ Prod.map id Prod.snd := by
    funext z
    simp only [read,cancellation hv hσ hg hq hs he]
    rfl
  rw [hfun, ← Measure.map_map hf hm.measurable, hm.map_eq]
  rfl

end Letters.Signals
