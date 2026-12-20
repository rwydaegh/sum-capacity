import Six.OutputSecondPilot

/-! Chain rule in the two possible orders of the last observations.
The reference for each observation is arbitrary. This makes the
result valid with the true marginal or with a Gaussian reference. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal

variable {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {X : Ω → V} {Y : Ω → W}

def givenD (μ : Measure Ω) (L : Ω → U) (X : Ω → V) (Q : Measure V) :=
  klDiv (μ.map (fun z => (L z,X z))) ((μ.map L).prod Q)

private theorem switched (ν : Measure U) (Q : Measure V) (R : Measure W)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    MeasurePreserving (fun z : (U × V) × W => ((z.1.1,z.2),z.1.2))
      ((ν.prod Q).prod R) ((ν.prod R).prod Q) :=
  ((measurePreserving_prodAssoc ν R Q).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc ν Q R))

private theorem total (Q : Measure V) (R : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [StandardBorelSpace W] [Nonempty W]
    (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y) :
    klDiv (μ.map (fun z => ((L z,X z),Y z))) (((μ.map L).prod Q).prod R) =
      givenD μ L X Q + givenD μ (fun z => (L z,X z)) Y R := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => ((L z,X z),Y z))) :=
    (Measure.isProbabilityMeasure_map_iff ((hl.prodMk hx).prodMk hy).aemeasurable).mpr inferInstance
  rw [LowDisintegrate.chain,LowDisintegrate.conditionalKL_eq,Measure.fst_map_prodMk (hl.prodMk hx) hy]
  rfl

theorem exchange (Q : Measure V) (R : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace W] [Nonempty W]
    (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y) :
    givenD μ L X Q + givenD μ (fun z => (L z,X z)) Y R =
      givenD μ L Y R + givenD μ (fun z => (L z,Y z)) X Q := by
  let e : (U × V) × W ≃ᵐ (U × W) × V :=
    ⟨⟨fun z => ((z.1.1,z.2),z.1.2), fun z => ((z.1.1,z.2),z.1.2),
      fun _ => rfl,fun _ => rfl⟩,(measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd,
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd⟩
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => ((L z,X z),Y z))) :=
    (Measure.isProbabilityMeasure_map_iff ((hl.prodMk hx).prodMk hy).aemeasurable).mpr inferInstance
  have he : (((μ.map L).prod Q).prod R).map e = ((μ.map L).prod R).prod Q :=
    (switched (μ.map L) Q R).map_eq
  rw [← total μ Q R hl hx hy, ← total μ R Q hl hy hx, kl_rearrange _ _ e,
    he,Measure.map_map e.measurable ((hl.prodMk hx).prodMk hy)]
  rfl

theorem givenD_assoc (R : Measure W) [IsProbabilityMeasure R]
    {B : Type} [MeasurableSpace B] {A : Ω → B}
    (hl : Measurable L) (hx : Measurable X) (ha : Measurable A) (hy : Measurable Y) :
    givenD μ (fun z => ((L z,X z),A z)) Y R =
      givenD μ (fun z => (L z,X z,A z)) Y R := by
  let e : (U × V) × B ≃ᵐ U × V × B := MeasurableEquiv.prodAssoc
  let f := fun z => ((L z,X z),A z)
  have hf : Measurable f := (hl.prodMk hx).prodMk ha
  let : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (f z,Y z))) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMk hy).aemeasurable).mpr inferInstance
  have he := kl_rearrange (μ.map (fun z => (f z,Y z))) ((μ.map f).prod R)
    (e.prodCongr (MeasurableEquiv.refl W))
  have hm := Measure.map_prod_map (μ.map f) R e.measurable measurable_id
  rw [Measure.map_id,Measure.map_map e.measurable hf] at hm
  rw [Measure.map_map (e.prodCongr (MeasurableEquiv.refl W)).measurable (hf.prodMk hy)] at he
  erw [← hm] at he
  exact he

/-- Revealing X after the pair (L,C) increases the conditional
divergence of Y by at most the information X gives about (C,Y)
given L. -/
theorem reveal (Q : Measure V) (R : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace W] [Nonempty W]
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {C : Ω → B} (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y) (hc : Measurable C)
    (hf : givenD μ L X Q ≠ ∞) :
    givenD μ (fun z => ((L z,C z),X z)) Y R ≤
      givenD μ (fun z => (L z,C z)) Y R + conditionalInfo μ L X (fun z => (C z,Y z)) := by
  have h := exchange μ Q R (hl.prodMk hc) hx hy
  rw [givenD_assoc μ Q hl hc hy hx] at h
  have h₁ : givenD μ (fun z => (L z,C z,Y z)) X Q =
      givenD μ L X Q + conditionalInfo μ L X (fun z => (C z,Y z)) :=
    information_chain μ Q hl hx (hc.prodMk hy)
  have h₂ : givenD μ (fun z => (L z,C z)) X Q =
      givenD μ L X Q + conditionalInfo μ L X C := information_chain μ Q hl hx hc
  rw [h₁,h₂,add_assoc,add_left_comm (givenD μ (fun z => (L z,C z)) Y R)] at h
  exact (le_add_self (a := givenD μ (fun z => ((L z,C z),X z)) Y R)
    (b := conditionalInfo μ L X C)).trans ((ENNReal.add_right_inj hf).mp h).le

end Six.OutputSecond

/-! Conditional entropy of the remaining blocks when the direct
pilot is added to the low pilot. The only required finiteness
conditions concern the original observations. -/

namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift Real
open scoped ENNReal

variable {Ω U W : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] {n m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {X : Ω → Space n} {C : Ω → W} {Y : Ω → Space m} {p θ q : ℝ}

def sideH (μ : Measure Ω) (L : Ω → U) (Y : Ω → Space m) (q : ℝ) :=
  m * log q + (∫ ω, ‖Y ω‖^2 ∂μ)/q - m - 2 * (givenD μ L Y (normal m q)).toReal

def freshH (μ : Measure Ω) (L : Ω → U) (C : Ω → W)
    (X : Ω → Space n) (Y : Ω → Space m) (θ q : ℝ) :=
  sideH (μ.prod (normal n θ)) (fun z => ((L z.1,C z.1),X z.1 + z.2)) (Y ∘ Prod.fst) q

omit [IsProbabilityMeasure μ] in
private theorem first_map {B : Type} [MeasurableSpace B] (T : Ω → B)
    (hT : Measurable T) (n : ℕ) (θ : ℝ) :
    (μ.prod (normal n θ)).map (T ∘ Prod.fst) = μ.map T := by
  rw [← Measure.map_map hT measurable_fst, ← Measure.fst, Measure.fst_prod]

theorem freshD (hl : Measurable L) (hx : Measurable X) :
    givenD (μ.prod (normal n θ)) (L ∘ Prod.fst) (fun z => X z.1 + z.2)
      (normal n (p+θ)) = afterKL μ X L p θ := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  have hm : Measurable (fun z : Ω × Space n => (X z.1 + z.2,L z.1)) :=
    ((hx.comp measurable_fst).add measurable_snd).prodMk (hl.comp measurable_fst)
  let : IsProbabilityMeasure (HeatShift.observation μ X L (normal n θ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [givenD, first_map μ L hl, afterKL,← HeatShift.swap (HeatShift.observation μ X L (normal n θ)),Measure.prod_swap,
    HeatShift.observation,Measure.map_map measurable_swap hm]
  rfl

theorem keep_reading (hl : Measurable L) (hx : Measurable X)
    (hc : Measurable C) (hy : Measurable Y)
    (hf : afterKL μ X (fun z => (L z,C z,Y z)) p θ ≠ ∞)
    (hg : givenD μ (fun z => (L z,C z)) Y (normal m q) ≠ ∞) :
    sideH μ (fun z => (L z,C z)) Y q -
      2 * (keptInfo μ θ L X (fun z => (C z,Y z))).toReal ≤ freshH μ L C X Y θ q := by
  let ν := μ.prod (normal n θ)
  let A := fun z : Ω × Space n => X z.1 + z.2
  let D := fun z => (C z,Y z)
  let P := fun z => (L z,C z)
  have ha : Measurable A := (hx.comp measurable_fst).add measurable_snd
  have hd : Measurable D := hc.prodMk hy
  have hp : Measurable P := hl.prodMk hc
  have he : afterKL μ X (fun z => (L z,C z,Y z)) p θ =
      givenD ν (L ∘ Prod.fst) A (normal n (p+θ)) + keptInfo μ θ L X D := by
    rw [← freshD μ (hl.prodMk hd) hx]
    exact information_chain ν _ (hl.comp measurable_fst) ha (hd.comp measurable_fst)
  rw [he] at hf
  obtain ⟨hlf,hkf⟩ := ENNReal.add_ne_top.mp hf
  have hi := reveal ν (normal n (p+θ)) (normal m q) (hl.comp measurable_fst) ha
    (hy.comp measurable_fst) (hc.comp measurable_fst) hlf
  have hb : givenD ν (fun z => (L z.1,C z.1)) (Y ∘ Prod.fst) (normal m q) =
      givenD μ P Y (normal m q) := by
    unfold givenD
    rw [← first_map μ P hp n θ, ← first_map μ _ (hp.prodMk hy) n θ]
    rfl
  change givenD ν (fun z => (P z.1,A z)) (Y ∘ Prod.fst) (normal m q) ≤
    givenD ν (fun z => (L z.1,C z.1)) (Y ∘ Prod.fst) (normal m q) +
      keptInfo μ θ L X D at hi
  rw [hb] at hi
  have hg' : givenD μ P Y (normal m q) ≠ ∞ := hg
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg',hkf⟩) hi
  rw [ENNReal.toReal_add hg' hkf] at hr
  have hm : (∫ z, ‖(Y ∘ Prod.fst) z‖^2 ∂ν) = ∫ ω, ‖Y ω‖^2 ∂μ :=
    measurePreserving_fst.hasLaw.integral_comp (f := fun z => ‖Y z‖^2) (by fun_prop)
  change sideH μ P Y q - 2 * (keptInfo μ θ L X D).toReal ≤
    sideH ν (fun z => (P z.1,A z)) (Y ∘ Prod.fst) q
  rw [sideH,sideH,hm]
  linarith only [hr]

end Six.OutputSecond

/-! Disclosing the interfering pilot and the low reading together.
The charge depends only on the joint law of these disclosures and
the clean non-low reading, even after retaining the other pilot. -/

namespace Six.OutputSecond
open MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal ProbabilityTheory

variable {Ω Ξ U V W B : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace B]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {O : Ω → U} {C : Ω → V} {F : U × Ξ → W} {L : Ξ → B}

def mi (μ : Measure Ω) (O : Ω → U) (C : Ω → V) :=
  givenD μ O C (μ.map C)

theorem process (ho : Measurable O) (hc : Measurable C) (hf : Measurable F) :
    mi (μ.prod ν) (fun z => F (O z.1,z.2)) (C ∘ Prod.fst) ≤ mi μ O C := by
  let P := μ.map (fun x => (O x,C x))
  let M := μ.map O
  let R := μ.map C
  let Q := M.prod R
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (ho.prodMk hc).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let f := fun z : (U × V) × Ξ => (F (z.1.1,z.2),z.1.2)
  have hm : Measurable f :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have ha : (P.prod ν).map f =
      (μ.prod ν).map (fun p => (F (O p.1,p.2),C p.1)) :=
    NoisyDisclosure.append_map μ ν (ho.prodMk hc) hm
  have hs : (M.prod ν).map F = (μ.prod ν).map (fun p => F (O p.1,p.2)) :=
    NoisyDisclosure.append_map μ ν ho hf
  have hp := switched M R ν
  have he : (Q.prod ν).map f = ((μ.prod ν).map (fun p => F (O p.1,p.2))).prod R := by
    rw [← hs]
    exact (((hf.measurePreserving (M.prod ν)).prod (MeasurePreserving.id R)).comp hp).map_eq
  have hk : klDiv (P.prod ν) (Q.prod ν) = klDiv P Q := by
    simpa only [Measure.compProd_const] using
      klDiv_compProd_left P Q (Kernel.const (U × V) ν)
  have h := (klDiv_map_le (P.prod ν) (Q.prod ν) hm).trans_eq hk
  rw [ha,he] at h
  unfold mi givenD
  rw [← Measure.map_map hc measurable_fst, ← Measure.fst, Measure.fst_prod]
  exact h

theorem disclose [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace W] [Nonempty W]
    (ho : Measurable O) (hc : Measurable C) (hf : Measurable F) (hl : Measurable L) :
    let Y := fun z : Ω × Ξ => F (O z.1,z.2)
    mi (μ.prod ν) (fun z => (L z.2,C z.1)) Y ≤
      mi (μ.prod ν) (L ∘ Prod.snd) Y + mi μ O C := by
  intro Y
  have hy : Measurable Y := hf.comp ((ho.comp measurable_fst).prodMk measurable_snd)
  have hz : Measurable (C ∘ (@Prod.fst Ω Ξ)) := hc.comp measurable_fst
  have hp := process μ ν ho hc ((hl.comp measurable_snd).prodMk hf)
  let : IsProbabilityMeasure ((μ.prod ν).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((μ.prod ν).map (C ∘ (@Prod.fst Ω Ξ))) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  have he := exchange (μ.prod ν) ((μ.prod ν).map (C ∘ (@Prod.fst Ω Ξ)))
    ((μ.prod ν).map Y) (hl.comp measurable_snd) hz hy
  exact (le_add_self.trans_eq he).trans (add_le_add le_rfl hp)

end Six.OutputSecond
