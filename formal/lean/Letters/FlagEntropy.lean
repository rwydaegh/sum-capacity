import Letters.LabelBalance
import Letters.JointSenders
import Letters.ListChannel
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Letters.PatternLaw
import Letters.MarkedRows
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Information in the random marks at a fixed public list. The posterior
probabilities are conditional means of the logistic pattern likelihoods. -/
noncomputable section

namespace Letters.FlagEntropy
open MeasureTheory ProbabilityTheory InformationTheory Set Real Ensemble Marks MarkFisher
  MarkMoment MarkPrediction
open scoped ENNReal InnerProductSpace

section Posterior

variable {A B : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] {α : Measure A} {β : Measure B} {ν : Measure (A × B)}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure ν]

private theorem slices (μ ν : Measure (A × B))
    (h : ∀ a (s : Set B), MeasurableSet s → μ ({a} ×ˢ s) = ν ({a} ×ˢ s)) :
    μ = ν := by
  ext s hs
  let t (a : A) := {a} ×ˢ (Prod.mk a ⁻¹' s)
  have he : s = ⋃ a, t a := by
    ext ⟨a,b⟩
    simp [t]
  have hm (a) : MeasurableSet (t a) :=
    (measurableSet_singleton a).prod (hs.preimage measurable_prodMk_left)
  have hd : Pairwise (Function.onFun Disjoint t) := by
    intro a b hab
    refine disjoint_left.mpr fun p hp hq => hab ?_
    exact (show p.1 = a from hp.1).symm.trans hq.1
  rw [he,measure_iUnion hd hm,measure_iUnion hd hm]
  exact tsum_congr fun a => h a _ (hs.preimage measurable_prodMk_left)

private theorem entropy_integrable {q : B → ℝ} (hm : Measurable q)
    (hb : ∀ y, q y ∈ Icc (0:ℝ) 1) :
    Integrable (fun y => q y * log (q y)) β := by
  refine (integrable_const (1:ℝ)).mono' (hm.mul hm.log).aestronglyMeasurable ?_
  filter_upwards with y
  obtain ⟨hl,hu⟩ := hb y
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [self_sub_one_le_mul_log hl],
    (mul_nonpos_of_nonneg_of_nonpos hl (log_nonpos hl hu)).trans zero_le_one⟩

/-- For a finite label with positive masses, a posterior specified on
rectangles suffices to evaluate the KL divergence from independence. -/
theorem kl_of_posterior (q : A → B → ℝ) (hm : ∀ a, Measurable (q a))
    (hb : ∀ a y, q a y ∈ Icc (0:ℝ) 1)
    (hp : ∀ a, 0 < α.real {a})
    (havg : ∀ a, ∫ y, q a y ∂β = α.real {a})
    (hj : ∀ a (s : Set B), MeasurableSet s → ν.real ({a} ×ˢ s) = ∫ y in s, q a y ∂β) :
    klDiv ν (α.prod β) ≠ ∞ ∧
    (klDiv ν (α.prod β)).toReal =
      (∫ y, ∑ a, q a y * log (q a y) ∂β) - ∑ a, α.real {a} * log (α.real {a}) := by
  let p (a : A) := α.real {a}
  let f (z : A × B) := q z.1 z.2 / p z.1
  have hf : Measurable f :=
    measurable_from_prod_countable_right fun a => (hm a).div_const (p a)
  have hn (z : A × B) : 0 ≤ f z := div_nonneg (hb _ _).1 (hp _).le
  have hq (a) : Integrable (q a) β := by
    refine (integrable_const (1:ℝ)).mono' (hm a).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hb a y).1]
    exact (hb a y).2
  have hi : Integrable f (α.prod β) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun a => (hq a).div_const (p a),Integrable.of_finite⟩
  have he : ν = (α.prod β).withDensity (fun z => ENNReal.ofReal (f z)) := by
    apply slices
    intro a s hs
    have hu := (measurableSet_singleton a).prod hs
    rw [withDensity_apply _ hu, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ hn), ← ofReal_measureReal (μ := ν), hj a s hs,
      setIntegral_prod f hi.integrableOn,integral_singleton,smul_eq_mul]
    change _ = ENNReal.ofReal (p a * ∫ y in s, q a y / p a ∂β)
    rw [integral_div,mul_div_cancel₀ _ (hp a).ne']
  have hac : ν ≪ α.prod β := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hr : (fun z => (ν.rnDeriv (α.prod β) z).toReal) =ᵐ[α.prod β] f := by
    rw [he]
    filter_upwards [Measure.rnDeriv_withDensity (α.prod β) hf.ennreal_ofReal] with z hz
    rw [hz,ENNReal.toReal_ofReal (hn z)]
  let F (z : A × B) := f z * log (f z)
  have hid (a : A) (y : B) : F (a,y) =
      (q a y * log (q a y) - q a y * log (p a)) / p a := by
    change q a y / p a * log (q a y / p a) = _
    by_cases h : q a y = 0
    · simp [h]
    rw [log_div h (hp a).ne']
    ring
  have ht (a) : Integrable (fun y => q a y * log (q a y)) β :=
    entropy_integrable (hm a) (hb a)
  have hF : Integrable F (α.prod β) := by
    refine (integrable_prod_iff (hf.mul hf.log).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun a => ?_,Integrable.of_finite⟩
    change Integrable (fun y => F (a,y)) β
    simp_rw [hid]
    exact ((ht a).sub ((hq a).mul_const _)).div_const _
  have hr' : (fun z => (ν.rnDeriv (α.prod β) z).toReal *
      log (ν.rnDeriv (α.prod β) z).toReal) =ᵐ[α.prod β] F := by
    filter_upwards [hr] with z hz
    change (ν.rnDeriv (α.prod β) z).toReal = f z at hz
    rw [hz]
  refine ⟨klDiv_ne_top hac ((integrable_rnDeriv_mul_log_iff hac).mp (hF.congr hr'.symm)),?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), ← integral_rnDeriv_mul_log hac,
    integral_congr_ae hr', integral_prod F hF,integral_fintype Integrable.of_finite,
    integral_finsetSum _ (fun a _ => ht a), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [hid]
  rw [smul_eq_mul,integral_div,integral_sub (ht a) ((hq a).mul_const _),integral_mul_const,
    havg a,mul_div_cancel₀ _ (hp a).ne']

end Posterior

section Information

variable {Ω A B C D : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → A} {Y : Ω → B} {f : A → C} {g : B → D}

def info (μ : Measure Ω) (L : Ω → A) (Y : Ω → B) :=
  klDiv (μ.map (fun ω => (L ω,Y ω))) ((μ.map L).prod (μ.map Y))

private theorem process (μ : Measure Ω) [IsProbabilityMeasure μ] (hL : Measurable L)
    (hY : Measurable Y) (hf : Measurable f) (hg : Measurable g) :
    info μ (f ∘ L) (g ∘ Y) ≤ info μ L Y := by
  let T := fun ω => (L ω,Y ω)
  have ht : Measurable T := hL.prodMk hY
  have h : Measurable (Prod.map f g) := hf.prodMap hg
  have he : (fun ω => ((f ∘ L) ω,(g ∘ Y) ω)) = Prod.map f g ∘ T := rfl
  rw [info,he,← Measure.map_map h ht,← Measure.map_map hf hL,← Measure.map_map hg hY,
    Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le _ _ h

theorem recode (μ : Measure Ω) [IsProbabilityMeasure μ] (hL : Measurable L)
    (hY : Measurable Y) (hf : Measurable f) (hg : Measurable g)
    {r : C → A} {s : D → B} (hr : Measurable r) (hs : Measurable s)
    (h₁ : Function.LeftInverse r f) (h₂ : Function.LeftInverse s g) :
    info μ (f ∘ L) (g ∘ Y) = info μ L Y := by
  apply le_antisymm (process μ hL hY hf hg)
  have h := process μ (hf.comp hL) (hg.comp hY) hr hs
  rwa [show r ∘ f ∘ L = L from funext fun ω => h₁ (L ω),
    show s ∘ g ∘ Y = Y from funext fun ω => h₂ (Y ω)] at h

omit [IsProbabilityMeasure μ] in
theorem transfer {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {T : Ω' → Ω}
    (ht : MeasurePreserving T μ' μ) (hL : Measurable L) (hY : Measurable Y) :
    info μ' (L ∘ T) (Y ∘ T) = info μ L Y := by
  have he : (fun ω => ((L ∘ T) ω,(Y ∘ T) ω)) = (fun z => (L z,Y z)) ∘ T := rfl
  rw [info,he,← Measure.map_map (hL.prodMk hY) ht.measurable,
    ← Measure.map_map hL ht.measurable,← Measure.map_map hY ht.measurable,ht.map_eq]
  rfl

end Information

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def pattern (x b : ℝ) (e : ι → E) (ω : (E × E) × (ι → ℝ)) :=
  bits x b e ω.1.1 ω.2

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem measurable_pattern (x b : ℝ) (e : ι → E) : Measurable (pattern x b e) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  simp only [preimage,mem_singleton_iff,pattern,bits,decide_eq_true_eq]
  exact measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) (by unfold mark; fun_prop)

private theorem prediction (x b ρ c : ℝ) (e : ι → E) (d : ι → Bool) :
    ∃ q : E → ℝ, Measurable q ∧ (∀ y, q y ∈ Icc (0:ℝ) 1) ∧
      (pair E)[(fun y => likelihood x b e d y.1) | observed E ρ c] =ᵐ[pair E]
        q ∘ noisy ρ c := by
  classical
  let p := fun y : E × E => likelihood x b e d y.1
  let r := (pair E)[p | observed E ρ c]
  have hm : observed E ρ c ≤ (inferInstance : MeasurableSpace (E × E)) :=
    (show Measurable (noisy (E := E) ρ c) by unfold noisy; fun_prop).comap_le
  have hi : Integrable p (pair E) :=
    fst_law.integrable_comp (likelihood_integrable x b e d)
  have hp (ω) : p ω ≤ 1 := by
    refine le_trans ?_ (likelihood_sum x b e ω.1).le
    exact Finset.single_le_sum (f := fun a => likelihood x b e a ω.1)
      (fun a _ => (likelihood_pos _ _ _ _ _).le) (Finset.mem_univ d)
  have hu := condExp_mono (m := observed E ρ c) hi (integrable_const (1 : ℝ)) (ae_of_all _ hp)
  rw [condExp_const hm] at hu
  have hl := condExp_nonneg (μ := pair E) (m := observed E ρ c) (f := p)
    (ae_of_all _ fun ω => (likelihood_pos _ _ _ _ _).le)
  have hr : Measurable[observed E ρ c] r := stronglyMeasurable_condExp.measurable
  obtain ⟨q,hq,he⟩ := hr.exists_eq_measurable_comp
  refine ⟨fun y => max 0 (min 1 (q y)),measurable_const.max (measurable_const.min hq),
    fun y => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_⟩
  filter_upwards [hl,hu] with ω hl' hu'
  change r ω = max 0 (min 1 ((q ∘ noisy ρ c) ω))
  change 0 ≤ r ω at hl'
  change r ω ≤ 1 at hu'
  rw [← he,min_eq_right hu',max_eq_right hl']


/-- The information at the specified noise level is the gain from using
that observation instead of pure noise to predict the finite vector. -/
theorem noise_information [DecidableEq ι] (x b ρ c : ℝ) (e : ι → E) :
    let I := info ((pair E).prod (draws ι)) (pattern x b e) (noisy ρ c ∘ Prod.fst)
    I ≠ ∞ ∧ I.toReal = loss x b e 0 1 - loss x b e ρ c := by
  let μ := (pair E).prod (draws ι)
  let L := pattern x b e
  let Y := noisy (E := E) ρ c
  let J := fun ω : (E × E) × (ι → ℝ) => (L ω,Y ω.1)
  have hL : Measurable L := measurable_pattern x b e
  have hY : Measurable Y := by unfold Y noisy; fun_prop
  have hJ : Measurable J := hL.prodMk (hY.comp measurable_fst)
  let : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((pair E).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  choose q hq hb hr using prediction x b ρ c e
  have hj (d : ι → Bool) (s : Set E) (hs : MeasurableSet s) :
      (μ.map J).real ({d} ×ˢ s) = ∫ y in s, q d y ∂(pair E).map Y := by
    rw [map_measureReal_apply hJ ((measurableSet_singleton d).prod hs),
      setIntegral_map hs (hq d).aestronglyMeasurable hY.aemeasurable]
    have he : J ⁻¹' ({d} ×ˢ s) = {ω | noisy ρ c ω.1 ∈ s ∧ bits x b e ω.1.1 ω.2 = d} := by
      ext ω
      exact and_comm
    rw [he]
    exact (PatternLaw.conditional x b ρ c e d hs).trans (integral_congr_ae
      (ae_restrict_of_ae (hr d)))
  have ha (d) : (μ.map L).real {d} = ∫ y, q d y ∂(pair E).map Y := by
    have hu := hj d univ MeasurableSet.univ
    rw [map_measureReal_apply hJ ((measurableSet_singleton d).prod MeasurableSet.univ),
      setIntegral_univ] at hu
    rw [map_measureReal_apply hL (measurableSet_singleton d)]
    simpa only [J,preimage,ofPred_and,mem_prod,mem_univ, ofPred_true,inter_univ] using hu
  have hv (d) : (μ.map L).real {d} = evidence x b e d := by
    rw [ha d,integral_map hY.aemeasurable (hq d).aestronglyMeasurable]
    refine (integral_congr_ae (hr d).symm).trans ?_
    rw [integral_condExp hY.comap_le]
    exact fst_law.integral_comp (likelihood_integrable x b e d).aestronglyMeasurable
  have hp (d) : 0 < (μ.map L).real {d} := (evidence_pos x b e d).trans_eq (hv d).symm
  have h := kl_of_posterior q hq hb hp (fun d => (ha d).symm) hj
  have ht : μ.map (Y ∘ Prod.fst) = (pair E).map Y := by
    rw [← Measure.map_map hY measurable_fst]
    rw [show μ.map Prod.fst = pair E from measurePreserving_fst.map_eq]
  change klDiv (μ.map J) ((μ.map L).prod (μ.map (Y ∘ Prod.fst))) ≠ ∞ ∧
    (klDiv (μ.map J) ((μ.map L).prod (μ.map (Y ∘ Prod.fst)))).toReal = _
  rw [ht]
  refine ⟨h.1,h.2.trans ?_⟩
  have hm : Measurable (fun y => ∑ d, q d y * log (q d y)) :=
    Finset.measurable_sum _ fun d _ => (hq d).mul (hq d).log
  rw [integral_map hY.aemeasurable hm.aestronglyMeasurable,PatternLaw.prediction_gain]
  simp_rw [hv]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hr] with ω hω
  exact Finset.sum_congr rfl fun d _ => congrArg (fun t => t * log t) (hω d).symm


/-- The decoder records a marked direction by zero and an unmarked
direction by one. -/
def encode (d : ι → Bool) (i : ι) : ℝ := if d i then 0 else 1

def decode (w : ι → ℝ) (i : ι) : Bool := decide (w i = 0)

omit [Fintype ι] in
theorem decode_encode : Function.LeftInverse (decode (ι := ι)) encode := by
  intro d
  funext i
  cases h : d i <;> simp [encode,decode,h]

omit [Fintype ι] in
theorem measurable_decode : Measurable (decode (ι := ι)) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  simp only [preimage,mem_singleton_iff,decode,decide_eq_true_eq]
  exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const

def marks (x b : ℝ) (e : ι → E) (u : (ι → ℝ) × E) := encode (bits x b e u.2 u.1)

omit [FiniteDimensional ℝ E] in
theorem measurable_marks (x b : ℝ) (e : ι → E) : Measurable (marks x b e) := by
  have hb : Measurable (fun u : (ι → ℝ) × E => bits x b e u.2 u.1) := by
    refine Measurable.of_eval fun i => measurable_to_bool ?_
    simp only [preimage,mem_singleton_iff,bits,decide_eq_true_eq]
    exact measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) (by unfold mark; fun_prop)
  have henc : Measurable (encode (ι := ι)) := measurable_of_countable _
  exact henc.comp hb

private theorem reflect {σ : ℝ} (hσ : σ^2 = 1) :
    MeasurePreserving (fun z : E => σ • z) (stdGaussian E) (stdGaussian E) := by
  have hn : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h : HasLaw id (GaussianList.gaussian E 1) (stdGaussian E) := by
    rw [GaussianList.gaussian_one]
    exact HasLaw.id
  have hs := ListChannel.scale one_pos hn h
  rw [hσ,one_mul,GaussianList.gaussian_one] at hs
  exact ⟨measurable_id.const_smul _,hs.map_eq⟩

/-- Auxiliary noise with either sign, added after drawing the marks. -/
private theorem rearrange {σ : ℝ} (hσ : σ^2 = 1) :
    MeasurePreserving (fun ω : (E × E) × (ι → ℝ) => ((ω.2,ω.1.1),σ • ω.1.2))
      ((pair E).prod (draws ι)) (((draws ι).prod (stdGaussian E)).prod (stdGaussian E)) :=
  ((MeasurePreserving.id _).prod (reflect hσ)).comp
    (((measurePreserving_prodAssoc (draws ι) (stdGaussian E) (stdGaussian E)).symm
      MeasurableEquiv.prodAssoc).comp Measure.measurePreserving_swap)

/-- In channel units the noisy vector is a scaled version of the
observation in the prediction experiment. A negative cross coefficient
only changes the sign of the independent Gaussian noise. -/
theorem scaled_information [DecidableEq ι] (x b : ℝ) (e : ι → E)
    {a v t : ℝ} (hv : 0 < v) (ht : 0 < t) (ha : a^2*t = 1) :
    let μ := (draws ι).prod (stdGaussian E)
    let L := marks x b e
    let Y := fun z : ((ι → ℝ) × E) × E => a • (√v • z.1.2) + z.2
    (info (μ.prod (stdGaussian E)) (L ∘ Prod.fst) Y).toReal =
      loss x b e 0 1 - loss x b e (Delta.corr v t) (Delta.spread v t) := by
  let L := marks x b e
  let Y := fun z : ((ι → ℝ) × E) × E => a • (√v • z.1.2) + z.2
  let μ := (pair E).prod (draws ι)
  let d := a * √(v+t)
  let σ := a * √t
  let O := noisy (E := E) (Delta.corr v t) (Delta.spread v t)
  have ho : Measurable O := by unfold O noisy; fun_prop
  have hσ : σ^2 = 1 := by unfold σ; rw [mul_pow,sq_sqrt ht.le,ha]
  have hn : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hd : d ≠ 0 := by unfold d; positivity
  have hc : d * Delta.corr v t = a * √v := by
    rw [Delta.corr,sqrt_div hv.le]
    unfold d
    field_simp
  have hs : d * Delta.spread v t = σ := by
    rw [Delta.spread,sqrt_div ht.le]
    unfold d σ
    field_simp
  let T := fun ω : (E × E) × (ι → ℝ) => ((ω.2,ω.1.1),σ • ω.1.2)
  have hY : Measurable Y := by unfold Y; fun_prop
  have he : Y ∘ T = (fun z : E => d • z) ∘ (O ∘ Prod.fst) := by
    funext ω
    simp only [Function.comp_apply,O,Y,T,noisy,smul_add,smul_smul,hc,hs]
  have hL : (L ∘ Prod.fst) ∘ T = encode ∘ pattern x b e := rfl
  have h := transfer (rearrange (ι := ι) (E := E) hσ)
    ((measurable_marks x b e).comp measurable_fst) hY
  change info μ ((L ∘ Prod.fst) ∘ T) (Y ∘ T) = _ at h
  rw [hL,he,recode (g := fun z : E => d • z) μ (measurable_pattern x b e) (ho.comp measurable_fst)
    (measurable_of_countable (f := encode)) (measurable_id.const_smul d) measurable_decode
    (measurable_id.const_smul d⁻¹) decode_encode (fun z => inv_smul_smul₀ hd z)] at h
  dsimp only
  rw [← h]
  exact (noise_information x b _ _ e).2


open Smoothed

/-- The conditional differential entropy with the actual uniform draws.
The loss at pure noise supplies the missing prior entropy of the marks. -/
theorem private_entropy [DecidableEq ι] (x b : ℝ) (e : ι → E)
    {a v t : ℝ} (hv : 0 < v) (ht : 0 < t) (ha : a^2*t = 1) :
    entropyGiven ((draws ι).prod (stdGaussian E)) (marks x b e)
      (fun z => a • (√v • z.2)) =
      entropy (stdGaussian E) (fun _ => (0:E)) +
      (Module.finrank ℝ E : ℝ) / 2 * log (1+a^2*v) +
      (loss x b e (Delta.corr v t) (Delta.spread v t) - loss x b e 0 1) := by
  let μ := (draws ι).prod (stdGaussian E)
  let L := marks x b e
  let X := fun z : (ι → ℝ) × E => a • (√v • z.2)
  let Y := fun z : ((ι → ℝ) × E) × E => X z.1 + z.2
  have hn : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hL : Measurable L := measurable_marks x b e
  have hX : Measurable X := (measurable_snd.const_smul (√v)).const_smul a
  have hx : HasLaw X (GaussianList.gaussian E (a^2*v)) μ :=
    ListChannel.scale hv hn (Signals.scaled measurePreserving_snd.hasLaw hv)
  have hz : MemLp (fun z : (ι → ℝ) × E => z.2) 2 μ :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_measurePreserving measurePreserving_snd
  have hi : Integrable (fun z => ‖X z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp
      ((hz.const_smul (√v)).const_smul a)
  have hu : 0 < a^2*v := by positivity
  have hbase := GaussianChannel.entropy_gaussian hX hu.le
    (hx.map_eq.trans (GaussianList.gaussian_eq_map _ hu))
  have h := entropy_sub_entropyGiven_eq_klDiv hL hX hi
  have hm : (μ.prod (stdGaussian E)).map (L ∘ Prod.fst) = μ.map L := by
    rw [← Measure.map_map hL measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hg : entropy μ X - entropyGiven μ L X =
      (info (μ.prod (stdGaussian E)) (L ∘ Prod.fst) Y).toReal := by
    rw [info,hm]
    exact h
  have hl : (info (μ.prod (stdGaussian E)) (L ∘ Prod.fst) Y).toReal =
      loss x b e 0 1 - loss x b e (Delta.corr v t) (Delta.spread v t) :=
    scaled_information x b e hv ht ha
  change entropyGiven μ L X = _
  rw [hbase,hl] at hg
  linarith


section FixedList

open JointList IndexRate
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem label_eq (e : Space n) (x b p v : ℝ) (V : I → Space n) :
    label e x b p v V = Prod.map (fun z => √(p-v) • z)
      (marks x b (fun i => Projection.direction e (V i))) := by
  classical
  funext u
  refine Prod.ext rfl ?_
  funext i
  change (if Receiver.marked e x b i (sample V u 0) then (0:ℝ) else 1) =
    (if decide (u.2.1 i < mark x b ⟪Projection.direction e (V i),u.2.2⟫_ℝ) then 0 else 1)
  simp only [decide_eq_true_eq]
  rfl

/-- The common Gaussian component is a known translation. After it is
removed, its value gives no extra information about the private vector. -/
theorem signal_entropy (e : Space n) (x b p : ℝ) (V : I → Space n)
    {a v t : ℝ} (hv : 0 < v) (ht : 0 < t) (ha : a^2*t = 1) :
    let d := fun i => Projection.direction e (V i)
    entropyGiven (seeds I (Space n)) (label e x b p v V) (fun u => a • signal p v u) =
      entropy (stdGaussian (Space n)) (fun _ => (0:Space n)) +
      (n:ℝ) / 2 * log (1+a^2*v) +
      (loss x b d (Delta.corr v t) (Delta.spread v t) - loss x b d 0 1) := by
  let d := fun i => Projection.direction e (V i)
  let A := fun z : Space n => √(p-v) • z
  let B := marks x b d
  let X := fun z : (I → ℝ) × Space n => a • (√v • z.2)
  let f := fun z : Space n × (I → ℝ) => a • z.1
  have hA : Measurable A := measurable_id.const_smul (√(p-v))
  have hB : Measurable B := measurable_marks x b d
  have hX : Measurable X := (measurable_snd.const_smul (√v)).const_smul a
  have hf : Measurable f := measurable_fst.const_smul a
  have he : (fun u : Seed I (Space n) => a • signal p v u) =
      fun u => X u.2 + f (Prod.map A B u) := by
    funext u
    rw [signal,smul_add,add_comm]
    rfl
  rw [label_eq,he]
  refine (entropyGiven_translate (μ := seeds I (Space n)) (hA.prodMap hB)
    (hX.comp measurable_snd) hf).trans ?_
  refine (Channel.entropyGiven_second (stdGaussian (Space n))
    ((draws I).prod (stdGaussian (Space n))) hA hB hX).trans ?_
  simpa only [Space,finrank_euclideanSpace_fin] using private_entropy x b d hv ht ha

end FixedList


section Rows

open JointList IndexRate Scaling Comparison Detection Separation LongLetter MarkedRows Price

variable {k n : ℕ} [Nonempty (Index k n)] {g τ : ℝ}

/-- The exact correction in the first private row at every fixed list. -/
theorem first_row (hn : 0 < n) (hw : 0 < w g k n) (a σ q : ℝ) (V : ListSpace k n) :
    Channel.row a
      (sender₁ (axis n) (x k n) (threshold (β k) (x k n)) (P k n) (w g k n) V)
      (sender₂ σ q V) true true =
        log (1+w g k n) + infoShift g k n V := by
  let b := threshold (β k) (x k n)
  have he := signal_entropy (axis n) (x k n) b (P k n) V hw one_pos
    (a := 1) (by norm_num)
  simp only [one_smul,one_pow,one_mul] at he
  rw [first_private]
  change 2 / (n:ℝ) * (entropyGiven (seeds (Index k n) (Space n))
    (label (axis n) (x k n) b (P k n) (w g k n) V) (signal (P k n) (w g k n)) - _) = _
  rw [he]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold infoShift
  dsimp only [b]
  field_simp
  ring

private theorem log_identity {v : ℝ} (hv : 0 < v) (hg : 0 < g) :
    log (1+g*v) = log (1+v) - (L g - log ((v+g⁻¹)/(v+1))) := by
  rw [L,log_div (by positivity) (by positivity),add_comm v 1,
    show 1+g*v = g*(v+g⁻¹) by field_simp; ring,
    log_mul hg.ne' (by positivity)]
  ring


/-- At the second receiver the residual after decoding the index leaves
the same correction less the normalized entropy difference. -/
theorem second_residual (hn : 0 < n) (hw : 0 < w g k n) (hg : 0 < g) (hτ : τ^2 = 1)
    (σ q : ℝ) (V : ListSpace k n) :
    2 / (n:ℝ) * (Channel.residual (τ*√g) (sender₂ σ q V)
      (sender₁ (axis n) (x k n) (threshold (β k) (x k n)) (P k n) (w g k n) V) -
      entropy (stdGaussian (Space n)) (fun _ => (0:Space n))) =
        log (1+w g k n) + infoShift g k n V - (L g - gap g k n V) := by
  let b := threshold (β k) (x k n)
  have hc : (τ*√g)^2 = g := by rw [mul_pow,hτ,sq_sqrt hg.le,one_mul]
  have he := signal_entropy (axis n) (x k n) b (P k n) V hw (inv_pos.mpr hg)
    (a := τ*√g) (by rw [hc,mul_inv_cancel₀ hg.ne'])
  rw [hc,log_identity hw hg] at he
  rw [Channel.residual_eq]
  change 2 / (n:ℝ) * (entropyGiven (seeds (Index k n) (Space n))
    (label (axis n) (x k n) b (P k n) (w g k n) V)
    (fun z => (τ*√g) • signal (P k n) (w g k n) z) - _) = _
  rw [he]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [infoShift,gap,Delta.deficit,Delta.penalty,Space,finrank_euclideanSpace_fin,b]
  field_simp
  ring

end Rows


end Letters.FlagEntropy
