import Six.OutputFiniteShift
import Six.OutputSecondDirect

/-! Subtracting a predictor which is measurable in the retained
observations does not change the conditional entropy. The Gaussian
reference variance may also change. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
  OutputFinite
open scoped ENNReal

variable {n : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → U} {X : Ω → Space n}
    {D : U → Space n} {p q : ℝ}

private theorem normalized_price {A : Type} [MeasurableSpace A]
    (J : Measure A) [IsProbabilityMeasure J] (ρ : Measure A) [SigmaFinite ρ]
    (Q : Measure A) [IsProbabilityMeasure Q] {Y : A → Space n}
    (hp : 0 < p) (hy : Measurable Y) (hi : Integrable (fun z => ‖Y z‖^2) J)
    (he : Q = ρ.withDensity (fun z => ENNReal.ofReal (GaussianList.pdf p (Y z))))
    (hk : klDiv J Q ≠ ∞) :
    n * log p + (∫ z, ‖Y z‖^2 ∂J)/p - n - 2 * (klDiv J Q).toReal =
      -(n * log (2 * π)) - n - 2 * ∫ z, llr J ρ z ∂J := by
  obtain ⟨ha,hb⟩ := (finite_pdf J ρ hp hy hi).mp (he ▸ hk)
  let c := (n:ℝ)/2 * log (2 * π * p)
  have hc : llr J Q =ᵐ[J] fun z => (‖Y z‖^2/(2*p) + c) + llr J ρ z := by
    rw [he]
    refine (llr_density J ρ ((GaussianList.continuous_pdf p).measurable.comp hy)
      (fun z => GaussianList.pdf_pos hp (Y z)) ha).trans ?_
    filter_upwards with z
    rw [Function.comp_apply,GaussianList.pdf,log_div (exp_pos _).ne'
      (show GaussianList.mass (Space n) p ≠ 0 by unfold GaussianList.mass; positivity),
      log_exp,GaussianList.mass,log_rpow (by positivity)]
    simp only [Space,finrank_euclideanSpace_fin,c]
    ring
  rw [toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hk).1 (by simp),integral_congr_ae hc,
    integral_add ((hi.div_const (2*p)).fun_add (integrable_const c)) hb,
    integral_add (hi.div_const _) (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_div]
  unfold c
  rw [log_mul (by positivity : 2 * π ≠ 0) hp.ne']
  ring

private theorem reversible {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (J Q : Measure A) [IsProbabilityMeasure J] [IsProbabilityMeasure Q]
    {f : A → B} {g : B → A} (hf : Measurable f) (hg : Measurable g)
    (he : g ∘ f = id) :
    klDiv (J.map f) (Q.map f) = klDiv J Q := by
  refine le_antisymm (klDiv_map_le J Q hf) ?_
  have h := klDiv_map_le (J.map f) (Q.map f) hg
  rwa [Measure.map_map hg hf,Measure.map_map hg hf,he,Measure.map_id,Measure.map_id] at h

theorem conditionalKL_scale {a : ℝ} (ha : a ≠ 0) (hq : 0 < q)
    (hv : Measurable V) (hx : Measurable X) :
    conditionalKL μ (fun z => a • X z) V (a^2*q) = conditionalKL μ X V q := by
  let f := fun z : Space n × U => (a • z.1,z.2)
  let g := fun z : Space n × U => (a⁻¹ • z.1,z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have he : g ∘ f = id := by
    funext z
    simp only [Function.comp_apply,g,f,inv_smul_smul₀ ha,id_eq]
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (X z,V z))) :=
    (Measure.isProbabilityMeasure_map_iff (hx.prodMk hv).aemeasurable).mpr inferInstance
  have hp : MeasurePreserving f ((normal n q).prod (μ.map V))
      ((normal n (a^2*q)).prod (μ.map V)) :=
    (scale a hq.le).prod (MeasurePreserving.id _)
  have hh := reversible (μ.map (fun z => (X z,V z))) ((normal n q).prod (μ.map V)) hf hg he
  rw [hp.map_eq,Measure.map_map hf (hx.prodMk hv)] at hh
  exact hh

theorem conditionalH_scale {a : ℝ} (ha : a ≠ 0) (hq : 0 < q)
    (hv : Measurable V) (hx : Measurable X) :
    conditionalH μ (fun z => a • X z) V (a^2*q) =
      n * log (a^2) + conditionalH μ X V q := by
  unfold conditionalH
  rw [conditionalKL_scale ha hq hv hx,log_mul (pow_ne_zero 2 ha) hq.ne']
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  ring

private theorem translated_kl (p : ℝ) (hv : Measurable V) (hx : Measurable X)
    (hd : Measurable D) :
    conditionalKL μ (fun z => X z + D (V z)) V p =
      klDiv (μ.map (fun z => (V z,X z)))
        (((μ.map V).prod (normal n p)).map (fun z => (z.1,-D z.1 + z.2))) := by
  let f := fun z : Space n × U => (z.2,-D z.2 + z.1)
  let g := fun z : U × Space n => (z.2 + D z.1,z.1)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have he : g ∘ f = id := by
    funext z
    refine Prod.ext ?_ rfl
    change -D z.2 + z.1 + D z.2 = z.1
    abel
  have hy : Measurable (fun z => X z + D (V z)) := hx.add (hd.comp hv)
  let J := μ.map (fun z => (X z + D (V z),V z))
  let : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hy.prodMk hv).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hj : J.map f = μ.map (fun z => (V z,X z)) := by
    unfold J
    rw [Measure.map_map hf (hy.prodMk hv)]
    exact congrArg (Measure.map · μ) (funext fun z => Prod.ext rfl (by
      change -D (V z) + (X z + D (V z)) = X z
      abel))
  have hr : ((normal n p).prod (μ.map V)).map f =
      ((μ.map V).prod (normal n p)).map (fun z => (z.1,-D z.1 + z.2)) := by
    rw [← Measure.prod_swap (μ := normal n p) (ν := μ.map V),Measure.map_map (by fun_prop) measurable_swap]
    rfl
  exact (reversible J ((normal n p).prod (μ.map V)) hf hg he).symm.trans
    (congrArg₂ klDiv hj hr)

private theorem translate_both (hp : 0 < p) (hq : 0 < q)
    (hv : Measurable V) (hx : Measurable X) (hd : Measurable D)
    (hx' : MemLp X 2 μ) (hd' : MemLp (D ∘ V) 2 μ) (hk : conditionalKL μ X V q ≠ ∞) :
    conditionalKL μ (fun z => X z + D (V z)) V p ≠ ∞ ∧
    conditionalH μ (fun z => X z + D (V z)) V p = conditionalH μ X V q := by
  let J := μ.map (fun z => (V z,X z))
  let : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hv.prodMk hx).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  let ρ := (μ.map V).prod (volume : Measure (Space n))
  let Q := ((μ.map V).prod (normal n p)).map (fun z => (z.1,-D z.1 + z.2))
  have hm : Measurable (fun z : U × Space n => (z.1,-D z.1 + z.2)) := by fun_prop
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let Y := fun z : U × Space n => z.2 + D z.1
  have hy : Measurable Y := measurable_snd.add (hd.comp measurable_fst)
  have hi : Integrable (fun z => ‖Y z‖^2) J := by
    unfold J
    rw [integrable_map_measure (by fun_prop) (hv.prodMk hx).aemeasurable]
    exact (hx'.add hd').norm.integrable_sq
  have hj : Integrable (fun z => ‖z.2‖^2) J := by
    unfold J
    rw [integrable_map_measure (by fun_prop) (hv.prodMk hx).aemeasurable]
    exact hx'.norm.integrable_sq
  have he : Q = ρ.withDensity (fun z => ENNReal.ofReal (GaussianList.pdf p (Y z))) := by
    have hu := shift_density (μ.map V) hp (show Measurable (fun z => -D z) from hd.neg)
    simpa only [sub_neg_eq_add] using hu
  have hr : conditionalKL μ X V q = klDiv J ((μ.map V).prod (normal n q)) := by
    rw [← HeatShift.swap J,Measure.prod_swap]
    unfold J
    rw [Measure.map_map measurable_swap (hv.prodMk hx)]
    rfl
  have hs : conditionalKL μ (fun z => X z + D (V z)) V p = klDiv J Q :=
    translated_kl p hv hx hd
  rw [hr] at hk
  have ht : klDiv J Q ≠ ∞ := by
    rw [he]
    apply (finite_pdf J ρ hp hy hi).mpr
    apply (finite_pdf J ρ hq measurable_snd hj).mp
    exact (product_density (μ.map V) hq ▸ hk : klDiv J _ ≠ ∞)
  refine ⟨hs.trans_ne ht,?_⟩
  have hh := (normalized_price J ρ Q hp hy hi he ht).trans
    (normalized_price J ρ _ hq measurable_snd hj (product_density (μ.map V) hq) hk).symm
  unfold conditionalH
  rw [hr,hs]
  unfold J at hh
  rw [integral_map (hv.prodMk hx).aemeasurable (by fun_prop),
    integral_map (hv.prodMk hx).aemeasurable (by fun_prop)] at hh
  exact hh

theorem conditionalKL_translate_finite (hp : 0 < p) (hq : 0 < q)
    (hv : Measurable V) (hx : Measurable X) (hd : Measurable D)
    (hx' : MemLp X 2 μ) (hd' : MemLp (D ∘ V) 2 μ) (hk : conditionalKL μ X V q ≠ ∞) :
    conditionalKL μ (fun z => X z + D (V z)) V p ≠ ∞ :=
  (translate_both hp hq hv hx hd hx' hd' hk).1

theorem conditionalH_translate (hp : 0 < p) (hq : 0 < q)
    (hv : Measurable V) (hx : Measurable X) (hd : Measurable D)
    (hx' : MemLp X 2 μ) (hd' : MemLp (D ∘ V) 2 μ) (hk : conditionalKL μ X V q ≠ ∞) :
    conditionalH μ (fun z => X z + D (V z)) V p = conditionalH μ X V q :=
  (translate_both hp hq hv hx hd hx' hd' hk).2

end Six.OutputSecond
