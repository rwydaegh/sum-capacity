import Letters.MarkedScheme
import Letters.LabelBalance
import Letters.GaussianChannel

/-! Conditional on the public list, each output loses precisely the
information disclosed by the list. Reordering the independent draws
relates the smoothed channel laws to the two normalized list experiments. -/
noncomputable section

namespace Letters.MarkedScheme

open MeasureTheory ProbabilityTheory InformationTheory Real IndexRate JointList
open Smoothed Comparison GaussianList ListIndex

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] {n k : ℕ} {p v σ τ g q : ℝ}

private theorem selected_gaussian (hq : 0 < q) (hσ : σ^2 = 1) :
    HasLaw (fun z : (ι → Space n) × ι => (σ * √q) • z.1 z.2)
      (gaussian (Space n) q) ((lists ι n).prod (Fano.uniform ι)) := by
  have hm : MeasurePreserving (fun z : Trial ι (Space n) => (z.1,z.2.1))
      (law ι (Space n)) ((lists ι n).prod (Fano.uniform ι)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have he : Measurable (fun z : (ι → Space n) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  refine ⟨(he.const_smul (σ * √q)).aemeasurable, ?_⟩
  erw [← hm.map_eq, Measure.map_map (he.const_smul (σ * √q)) hm.measurable]
  exact (input₂_law hq hσ).map_eq

private theorem scaled_pair {a b : ℝ} (hv : 0 < v) (hp : v < p)
    (hq : 0 < q) (hσ : σ^2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasLaw (fun z : Seed ι (Space n) × (ι → Space n) × ι =>
      a • signal p v z.1 + b • ((σ * √q) • z.2.1 z.2.2))
      (gaussian (Space n) (a^2*p + b^2*q))
      ((seeds ι (Space n)).prod ((lists ι n).prod (Fano.uniform ι))) := by
  have hp' := hv.trans hp
  have he : Measurable (fun z : (ι → Space n) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact Signals.combine (by positivity) (by positivity)
    ((ListChannel.scale hp' ha (signal_law hv hp)).fun_comp measurePreserving_fst.hasLaw)
    ((ListChannel.scale hq hb (selected_gaussian hq hσ)).fun_comp measurePreserving_snd.hasLaw)
    (indepFun_prod ((measurable_signal p v).const_smul a)
      ((he.const_smul (σ * √q)).const_smul b))

theorem mix₁_gaussian (hv : 0 < v) (hp : v < p) (hq : 0 < q)
    (hg : 0 < g) (hσ : σ^2 = 1) :
    HasLaw (mix₁ p v σ g q) (gaussian (Space n) (p + g*q)) (source₁ ι n) := by
  have hs : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h := (scaled_pair hv hp hq hσ one_ne_zero (show σ * √g ≠ 0 by positivity)).fun_comp
    (exchange (lists ι n) (seeds ι (Space n)) (Fano.uniform ι)).hasLaw
  simp only [one_smul, one_pow, one_mul, mul_pow, hσ, sq_sqrt hg.le] at h
  exact h

theorem mix₂_gaussian (hv : 0 < v) (hp : v < p) (hq : 0 < q)
    (hg : 0 < g) (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    HasLaw (mix₂ p v σ τ g q) (gaussian (Space n) (g*p + q)) (source₂ ι n) := by
  have ht : τ ≠ 0 := by intro h; rw [h] at hτ; norm_num at hτ
  have hm : MeasurePreserving (fun z : Source₂ ι n => (z.2.2,z.1,z.2.1))
      (source₂ ι n) ((seeds ι (Space n)).prod ((lists ι n).prod (Fano.uniform ι))) :=
    Measure.measurePreserving_swap.comp ((measurePreserving_prodAssoc (lists ι n)
      (Fano.uniform ι) (seeds ι (Space n))).symm MeasurableEquiv.prodAssoc)
  have h := (scaled_pair hv hp hq hσ (show τ * √g ≠ 0 by positivity) one_ne_zero).fun_comp
    hm.hasLaw
  simp only [one_smul, one_pow, one_mul, mul_pow, hτ, sq_sqrt hg.le] at h
  exact h.congr (ae_of_all _ fun _ => add_comm _ _)

private theorem kl_scale {A : Type} [MeasurableSpace A] (J R : Measure (A × Space n))
    [IsProbabilityMeasure J] [IsProbabilityMeasure R] {a : ℝ} (ha : a ≠ 0) :
    let F := Prod.map (id : A → A) (fun y : Space n => a • y)
    klDiv (J.map F) (R.map F) = klDiv J R := by
  intro F
  let G := Prod.map (id : A → A) (fun y : Space n => a⁻¹ • y)
  have hf : Measurable F := measurable_fst.prodMk (measurable_snd.const_smul a)
  have hg : Measurable G := measurable_fst.prodMk (measurable_snd.const_smul a⁻¹)
  have hgf : G ∘ F = id := by
    funext z
    simp [F, G, Prod.map, smul_smul, ha]
  refine le_antisymm (klDiv_map_le J R hf) ?_
  have h := klDiv_map_le (J.map F) (R.map F) hg
  rw [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_id] at h
  exact h

omit [MeasurableSingletonClass ι] [Nonempty ι] in
private theorem scaled_disclosure {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ι → Space n} {X : Ω → Space n}
    (hL : Measurable L) (hX : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) μ)
    {a l : ℝ} (ha : a ≠ 0)
    (hj : (μ.prod (stdGaussian (Space n))).map (fun p => (L p.1, a • (X p.1 + p.2))) =
      (full ι (Space n) l).fst) :
    entropy μ X - entropyGiven μ L X = (disclosure (full ι (Space n) l)).toReal := by
  let Z := μ.prod (stdGaussian (Space n))
  let Y := fun p : Ω × Space n => X p.1 + p.2
  let f := fun y : Space n => a • y
  let J := Z.map (fun p => (L p.1,Y p))
  let R := (μ.map L).prod (Z.map Y)
  have hy : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have hf : Measurable f := measurable_id.const_smul a
  have hl : Measurable (fun p : Ω × Space n => L p.1) := hL.comp measurable_fst
  have hL' : Z.map (fun p => L p.1) = μ.map L := by
    change Z.map (L ∘ Prod.fst) = _
    rw [← Measure.map_map hL measurable_fst]
    simp [Z]
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Z.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hy).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  have hJ : J.map (Prod.map id f) = (full ι (Space n) l).fst := by
    unfold J
    erw [Measure.map_map (measurable_fst.prodMk (hf.comp measurable_snd)) (hl.prodMk hy)]
    exact hj
  have hR : R.map (Prod.map id f) =
      (full ι (Space n) l).fst.fst.prod (full ι (Space n) l).fst.snd := by
    change Z.map (fun p => (L p.1,(f ∘ Y) p)) = _ at hj
    rw [← hj, Measure.fst_map_prodMk hl (hf.comp hy), Measure.snd_map_prodMk hl (hf.comp hy),
      hL', ← Measure.map_map hf hy]
    unfold R
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  have h := kl_scale J R ha
  dsimp only at h
  rw [hJ,hR] at h
  exact (entropy_sub_entropyGiven_eq_klDiv hL hX hi).trans (congrArg ENNReal.toReal h.symm)

omit [Nonempty ι] in
theorem normalized₁ (hv : 0 < v) (hp : v < p) (hq : 0 < q)
    (hg : 0 < g) (hσ : σ^2 = 1) :
    ((source₁ ι n).prod (stdGaussian (Space n))).map (fun z =>
      (z.1.1,(1 / √(1+p)) • (mix₁ p v σ g q z.1 + z.2))) =
        (full ι (Space n) (√(g*q/(1+p)))).fst := by
  let V := lists ι n
  let J := Fano.uniform ι
  let S := seeds ι (Space n)
  let N := stdGaussian (Space n)
  have hm : MeasurePreserving (fun z : Trial ι (Space n) => ((z.1,z.2.2.1,z.2.1),z.2.2.2.1))
      (law ι (Space n)) ((source₁ ι n).prod N) :=
    ((measurePreserving_prodAssoc V (S.prod J) N).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id V).prod ((Measure.measurePreserving_swap.prod
        (MeasurePreserving.id N)).comp ((measurePreserving_prodAssoc J S N).symm
          MeasurableEquiv.prodAssoc))).comp (marginal_law measurePreserving_fst))
  have hy : Measurable (fun z : Source₁ ι n × Space n =>
      (1 / √(1+p)) • (mix₁ p v σ g q z.1 + z.2)) :=
    (((measurable_mix₁ p v σ g q).comp measurable_fst).add measurable_snd).const_smul (1 / √(1+p))
  have hx := ((measurable_fst.fst.prodMk hy).comp hm.measurable)
  rw [← hm.map_eq, Measure.map_map (measurable_fst.fst.prodMk hy) hm.measurable,
    ← first_law hv hp hq hg hσ]
  exact (Measure.fst_map_prodMk hx measurable_snd.fst).symm

omit [Nonempty ι] in
theorem normalized₂ (hv : 0 < v) (hp : v < p) (hq : 0 < q)
    (hg : 0 < g) (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    ((source₂ ι n).prod (stdGaussian (Space n))).map (fun z =>
      (z.1.1,(σ / √(1+g*p)) • (mix₂ p v σ τ g q z.1 + z.2))) =
        (full ι (Space n) (√(q/(1+g*p)))).fst := by
  let V := lists ι n
  let J := Fano.uniform ι
  let S := seeds ι (Space n)
  let N := stdGaussian (Space n)
  have hm : MeasurePreserving (fun z : Trial ι (Space n) => ((z.1,z.2.1,z.2.2.1),z.2.2.2.2))
      (law ι (Space n)) ((source₂ ι n).prod N) :=
    ((measurePreserving_prodAssoc V (J.prod S) N).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id V).prod ((measurePreserving_prodAssoc J S N).symm
        MeasurableEquiv.prodAssoc)).comp (marginal_law measurePreserving_snd))
  have hy : Measurable (fun z : Source₂ ι n × Space n =>
      (σ / √(1+g*p)) • (mix₂ p v σ τ g q z.1 + z.2)) :=
    (((measurable_mix₂ p v σ τ g q).comp measurable_fst).add measurable_snd).const_smul (σ / √(1+g*p))
  have hx := ((measurable_fst.fst.prodMk hy).comp hm.measurable)
  rw [← hm.map_eq, Measure.map_map (measurable_fst.fst.prodMk hy) hm.measurable,
    ← second_law hv hp hq hg hσ hτ]
  have hh := Measure.fst_map_prodMk (μ := law ι (Space n)) hx measurable_snd.fst
  refine hh.symm.trans ?_
  apply congrArg Measure.fst
  apply congrArg (Measure.map · (law ι (Space n)))
  funext z
  change ((z.1,(σ / √(1+g*p)) • (input₂ σ q z + (τ * √g) • input₁ p v z +
    z.2.2.2.2)),z.2.1) = data₂ p v σ τ g q z
  rw [add_comm (input₂ σ q z)]
  rfl


private theorem scaled_output {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → Index k n → Space n} {X : Ω → Space n}
    (hn : 0 < n) (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖^2) μ) {u a l : ℝ} (hu : 0 < u)
    (hx : HasLaw X (gaussian (Space n) u) μ) (ha : a ≠ 0)
    (hj : (μ.prod (stdGaussian (Space n))).map (fun p => (L p.1, a • (X p.1 + p.2))) =
      (full (Index k n) (Space n) l).fst) :
    2 / (n:ℝ) * (entropyGiven μ L X - entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))) =
      log (1 + u) - ListLoss.cost k n l := by
  have hc := scaled_disclosure hL hX hi ha hj
  have he := GaussianChannel.entropy_gaussian hX hu.le
    (hx.map_eq.trans (gaussian_eq_map _ hu))
  simp only [Space, finrank_euclideanSpace_fin] at he
  rw [← disclosure_eq hn l, ← hc, he]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable [Nonempty (Index k n)]

/-- The first output entropy above noise after revealing the public list,
in doubled nats per coordinate. -/
theorem list_output₁ (hn : 0 < n) (hg : 0 < g) (hv : 0 < v) (hp : v < P k n)
    (hσ : σ^2 = 1) :
    2 / (n:ℝ) * (entropyGiven (source₁ (Index k n) n) Prod.fst
      (mix₁ (P k n) v σ g (Q k n)) - entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))) =
      log (Sharp.B₁ g (P k n) (Q k n)) - MarkedPhase.e₁ g k n := by
  have hq : 0 < Q k n := by unfold Q; positivity
  have hp' := hv.trans hp
  unfold Sharp.B₁ MarkedPhase.e₁ ListLoss.first
  rw [add_assoc]
  exact scaled_output hn measurable_fst (measurable_mix₁ _ _ _ _ _)
    (energy_mix₁ hn hq hσ _ _ _) (add_pos hp' (mul_pos hg hq)) (mix₁_gaussian hv hp hq hg hσ)
    (show 1 / √(1+P k n) ≠ 0 by positivity) (normalized₁ hv hp hq hg hσ)

/-- The corresponding entropy at receiver two. The sign of either
cross gain can be chosen independently. -/
theorem list_output₂ (hn : 0 < n) (hg : 0 < g) (hv : 0 < v) (hp : v < P k n)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    2 / (n:ℝ) * (entropyGiven (source₂ (Index k n) n) Prod.fst
      (mix₂ (P k n) v σ τ g (Q k n)) - entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))) =
      log (Sharp.B₂ g (P k n) (Q k n)) - MarkedPhase.e₂ g k n := by
  have hq : 0 < Q k n := by unfold Q; positivity
  have hp' := hv.trans hp
  have hs : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  unfold Sharp.B₂ MarkedPhase.e₂ ListLoss.second
  rw [add_assoc]
  exact scaled_output hn measurable_fst (measurable_mix₂ _ _ _ _ _ _)
    (energy_mix₂ hn hq hσ _ _ _ _) (add_pos (mul_pos hg hp') hq)
    (mix₂_gaussian hv hp hq hg hσ hτ) (show σ / √(1+g*P k n) ≠ 0 by positivity)
    (normalized₂ hv hp hq hg hσ hτ)

end Letters.MarkedScheme
