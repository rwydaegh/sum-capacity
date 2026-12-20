import Six.OutputSecondLabel

/-! Adding an independent sample to the conditioning variables has
zero cost. This also supplies finiteness after scaling an interfering
reading and adding an independent random displacement. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal ProbabilityTheory

variable {Ω Ξ U V W : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → U} {X : Ω → V} {f : U → W}

theorem givenD_shrink (Q : Measure V) [IsProbabilityMeasure Q]
    (hl : Measurable L) (hx : Measurable X) (hf : Measurable f) :
    givenD μ (f ∘ L) X Q ≤ givenD μ L X Q := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (L z,X z))) :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hx).aemeasurable).mpr inferInstance
  have hm := Measure.map_prod_map (μ.map L) Q hf measurable_id
  rw [Measure.map_id,Measure.map_map hf hl] at hm
  have h := klDiv_map_le (μ.map (fun z => (L z,X z))) ((μ.map L).prod Q)
    (hf.prodMap measurable_id)
  rw [← hm,Measure.map_map (hf.prodMap measurable_id) (hl.prodMk hx)] at h
  exact h

theorem givenD_aux (Q : Measure V) [IsProbabilityMeasure Q]
    (hl : Measurable L) (hx : Measurable X) :
    givenD (ν.prod μ) (fun z => (z.1,L z.2)) (X ∘ Prod.snd) Q = givenD μ L X Q := by
  let J := μ.map (fun z => (L z,X z))
  let R := μ.map L
  let : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hx).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let e : (Ξ × U) × V ≃ᵐ Ξ × U × V := MeasurableEquiv.prodAssoc
  have hj : MeasurePreserving (fun z => (z.1,L z.2,X z.2)) (ν.prod μ) (ν.prod J) :=
    (MeasurePreserving.id ν).prod ((hl.prodMk hx).measurePreserving μ)
  have hr : MeasurePreserving (fun z => (z.1,L z.2)) (ν.prod μ) (ν.prod R) :=
    (MeasurePreserving.id ν).prod (hl.measurePreserving μ)
  have hs : klDiv (ν.prod J) (ν.prod (R.prod Q)) = klDiv J (R.prod Q) := by
    rw [← HeatShift.swap,Measure.prod_swap,Measure.prod_swap]
    simpa only [Measure.compProd_const] using klDiv_compProd_left J (R.prod Q) (Kernel.const (U × V) ν)
  have h := kl_rearrange ((ν.prod μ).map (fun z => ((z.1,L z.2),X z.2)))
    ((ν.prod R).prod Q) e
  have hc : Measurable (fun z : Ξ × Ω => ((z.1,L z.2),X z.2)) :=
    hr.measurable.prodMk (hx.comp measurable_snd)
  rw [Measure.map_map e.measurable hc] at h
  erw [hj.map_eq,Measure.prodAssoc_prod] at h
  rw [givenD,hr.map_eq]
  exact h.trans hs

variable {m : ℕ} {Y : Ω → Space m} {K : Ξ → W}

theorem sideH_aux (q : ℝ) (hl : Measurable L) (hy : Measurable Y) (hk : Measurable K) :
    sideH (ν.prod μ) (fun z => (K z.1,L z.2)) (Y ∘ Prod.snd) q = sideH μ L Y q := by
  let ρ := ν.map K
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr inferInstance
  have he := (hk.measurePreserving ν).prod (MeasurePreserving.id μ)
  have hf : Measurable (fun z : W × Ω => (z.1,L z.2)) :=
    measurable_fst.prodMk (hl.comp measurable_snd)
  have hg : Measurable (Y ∘ (@Prod.snd W Ω)) := hy.comp measurable_snd
  have ht := sideH_comp (ρ.prod μ) (ν.prod μ) q hf hg he
  refine ht.symm.trans ?_
  rw [sideH,sideH,givenD_aux μ ρ (normal m q) hl hy]
  simp only [Function.comp_apply]
  rw [integral_fun_snd (fun z => ‖Y z‖^2),probReal_univ,one_smul]

theorem finite_sum {a g : ℝ} {D : Ξ → Space m} {T : Ξ × U → W}
    (hg : 0 < g) (ha : a^2 = g) (hl : Measurable L) (hy : Measurable Y)
    (hd : Measurable D) (ht : Measurable T) (hy' : MemLp Y 2 μ) (hd' : MemLp D 2 ν)
    (hf : givenD μ L Y (normal m 1) ≠ ∞) :
    let S := fun z : Ξ × Ω => T (z.1,L z.2)
    let B := fun z : Ξ × Ω => D z.1 + a • Y z.2
    MemLp B 2 (ν.prod μ) ∧ givenD (ν.prod μ) S B (normal m g) ≠ ∞ := by
  intro S B
  have ha₀ : a ≠ 0 := by intro h; rw [← ha,h] at hg; norm_num at hg
  let M := ν.prod μ
  let J := fun z : Ξ × Ω => (z.1,L z.2)
  have hj : Measurable J := measurable_fst.prodMk (hl.comp measurable_snd)
  have hk : conditionalKL M (Y ∘ Prod.snd) J 1 ≠ ∞ := by
    have hu := (givenD_aux μ ν (normal m 1) hl hy).trans_ne hf
    rw [flip_given _ _ hj (hy.comp measurable_snd)] at hu
    exact hu
  have hy₀ : Measurable (Y ∘ (@Prod.snd Ξ Ω)) := hy.comp measurable_snd
  have he := conditionalKL_scale (μ := M) ha₀ one_pos hj hy₀
  rw [ha,mul_one] at he
  have hx : Measurable (fun z : Ξ × Ω => a • Y z.2) := hy₀.const_smul a
  have hx' : MemLp (fun z : Ξ × Ω => a • Y z.2) 2 M := (hy'.comp_snd ν).const_smul a
  have hD : Measurable (fun z : Ξ × U => D z.1) := hd.comp measurable_fst
  have hD' : MemLp (D ∘ Prod.fst) 2 M := hd'.comp_fst μ
  have hh := conditionalKL_translate_finite hg hg hj hx hD hx' hD' (he.trans_ne hk)
  have heq : B = fun z : Ξ × Ω => a • Y z.2 + D z.1 := funext fun _ => add_comm _ _
  have hb : Measurable B := (hd.comp measurable_fst).add hx
  have hi : givenD M J B (normal m g) ≠ ∞ := by
    rw [flip_given M _ hj hb,heq]
    exact hh
  exact ⟨hD'.add hx',ne_top_of_le_ne_top hi (givenD_shrink M _ hj hb ht)⟩

end Six.OutputSecond
