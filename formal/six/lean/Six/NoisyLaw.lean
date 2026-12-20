import Six.Operational

/-! Marginal laws when the interference is coupled to a Gaussian.
The same clean observation can be used in either coupling because
the price depends only on the two output distributions. -/

noncomputable section

namespace Six.Noisy

open Letters Letters.Channel Letters.Channel.GaussianInputs MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {n : ℕ} (x y : Word n) {a g t q : ℝ}

private theorem from_source {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {μ : Measure Ω} {ν : Measure E} {η : Measure F} {f : Ω → E}
    {h : E → F} (hf : MeasurePreserving f μ ν) (hh : Measurable h)
    (hp : MeasurePreserving (h ∘ f) μ η) : MeasurePreserving h ν η := by
  refine ⟨hh, ?_⟩
  rw [← hf.map_eq, Measure.map_map hh hf.measurable, hp.map_eq]

/-- Add Gaussian noise after drawing the finite index. -/
theorem law_index (t : ℝ) :
    MeasurePreserving (fun z : x.I × Space n => x.X z.1 + z.2)
      (x.p.dist.prod (normal n t)) (x.law t) := by
  have hx : MeasurePreserving x.X x.p.dist (x.p.dist.map x.X) :=
    ⟨measurable_of_finite _, rfl⟩
  have hs : MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((x.p.dist.map x.X).prod (normal n t)) (x.law t) :=
    ⟨measurable_fst.add measurable_snd, rfl⟩
  exact hs.comp (hx.prod (MeasurePreserving.id _))

private theorem prob_atom {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Entropy.Law ι) (i : ι) :
    p.dist {i} = ENNReal.ofReal (p.prob i) := by
  classical
  simp [Entropy.Law.dist, Set.indicator, Set.mem_singleton_iff]

theorem join_index (a : ℝ) :
    MeasurePreserving (fun z : x.I × y.I => z) (x.p.dist.prod y.p.dist) (x.join y a).p.dist := by
  change MeasurePreserving id (x.p.dist.prod y.p.dist) (ShiftLaw.mix x.p y.p).dist
  refine ⟨measurable_id, ?_⟩
  rw [Measure.map_id]
  apply Measure.ext_of_singleton
  rintro ⟨i,j⟩
  rw [prob_atom, ← Set.singleton_prod_singleton, Measure.prod_prod, prob_atom, prob_atom]
  exact (ENNReal.ofReal_mul (x.p.nonneg i)).symm

/-- A signed, scaled clean reading of the second word has the required
noise variance for the first receiver. -/
theorem interferer (ha : a^2 = g) :
    MeasurePreserving (fun z : x.I × Space n => x.X z.1 + a • z.2)
      (x.p.dist.prod (y.law 1)) ((x.join y a).law g) := by
  have hi := ((MeasurePreserving.id x.p.dist).prod (law_index y 1)).comp
    (measurePreserving_prodAssoc x.p.dist y.p.dist (normal n 1))
  have hs := scale (n := n) a (show (0 : ℝ) ≤ 1 by norm_num)
  rw [ha, mul_one] at hs
  have ho := (law_index (x.join y a) g).comp ((join_index x y a).prod hs)
  refine from_source hi (((measurable_of_finite x.X).comp measurable_fst).add
    (measurable_snd.const_smul a)) ?_
  convert ho using 1
  funext z
  change x.X z.1.1 + a • (y.X z.1.2 + z.2) = x.X z.1.1 + a • y.X z.1.2 + a • z.2
  rw [smul_add, add_assoc]

/-- Continuing the same word by independent Gaussian noise adds variances. -/
theorem continue_law (ht : 0 ≤ t) (hq : 0 ≤ q) :
    ((x.law t).prod (normal n q)).map (fun z => z.1 + z.2) = x.law (t + q) := by
  have hs : MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((normal n t).prod (normal n q)) (normal n (t+q)) := by
    have he : GaussianInputs.mix (n := n) 1 = fun z => z.1 + z.2 := by
      funext z
      simp [GaussianInputs.mix]
    simpa only [he, one_pow, one_mul] using
      (mix_law (n := n) 1 ht hq)
  have hi := (law_index x t).prod (MeasurePreserving.id (normal n q))
  have ho := (law_index x (t+q)).comp (((MeasurePreserving.id x.p.dist).prod hs).comp
    (measurePreserving_prodAssoc x.p.dist (normal n t) (normal n q)))
  refine (from_source hi (measurable_fst.add measurable_snd) ?_).map_eq
  convert ho using 1
  funext z
  exact add_assoc _ _ _


/-- Couple the two observed signals by adding the same independent word.
The change in mean square is multiplied by the power gain, for either sign. -/
theorem replace_interference (ha : a^2 = g) (hq : 0 ≤ q)
    (η : Measure (Space n × Space n)) [IsProbabilityMeasure η]
    (h₁ : η.map Prod.fst = y.law 1) (h₂ : η.map Prod.snd = normal n q)
    {L : ℝ} (hL : 0 ≤ L)
    (hc : (∫⁻ v, ENNReal.ofReal (‖v.1 - v.2‖ ^ 2) ∂η) ≤ ENNReal.ofReal L) :
    ∃ U V : x.I × (Space n × Space n) → Space n,
      MeasurePreserving U (x.p.dist.prod η) ((x.join y a).law g) ∧
      MeasurePreserving V (x.p.dist.prod η) (x.law (g*q)) ∧
      Integrable (fun z => ‖V z - U z‖ ^ 2) (x.p.dist.prod η) ∧
      (∫ z, ‖V z - U z‖ ^ 2 ∂x.p.dist.prod η) ≤ g*L := by
  let U := fun z : x.I × (Space n × Space n) => x.X z.1 + a • z.2.1
  let V := fun z : x.I × (Space n × Space n) => x.X z.1 + a • z.2.2
  have hf : MeasurePreserving Prod.fst η (y.law 1) := ⟨measurable_fst, h₁⟩
  have hs : MeasurePreserving Prod.snd η (normal n q) := ⟨measurable_snd, h₂⟩
  have hscale := scale (n := n) a hq
  rw [ha] at hscale
  refine ⟨U, V, (interferer x y ha).comp ((MeasurePreserving.id _).prod hf),
    (law_index x (g*q)).comp ((MeasurePreserving.id _).prod (hscale.comp hs)), ?_⟩
  let c := fun v : Space n × Space n => ‖v.1 - v.2‖ ^ 2
  have hm : Measurable c := by unfold c; fun_prop
  have hn : 0 ≤ᵐ[η] c := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable c η :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hc ENNReal.ofReal_lt_top)⟩
  have hb : (∫ v, c v ∂η) ≤ L := by
    rw [← ENNReal.ofReal_le_ofReal_iff hL, ofReal_integral_eq_lintegral_ofReal hi hn]
    exact hc
  have he : (fun z => ‖V z - U z‖ ^ 2) = fun z => g * (c ∘ Prod.snd) z := by
    funext z
    dsimp [V,U,c]
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ha, norm_sub_rev z.2.2]
  rw [he]
  have hproj : MeasurePreserving Prod.snd (x.p.dist.prod η) η := measurePreserving_snd
  refine ⟨(hproj.hasLaw.integrable_comp hi).const_mul g, ?_⟩
  rw [integral_const_mul, hproj.hasLaw.integral_comp hm.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left hb (ha ▸ sq_nonneg a)

end Six.Noisy

