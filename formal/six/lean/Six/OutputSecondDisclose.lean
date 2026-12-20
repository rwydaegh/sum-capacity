import Six.OutputSecondExchange
import Six.OutputFiniteTranslate

/-! Splitting the original high reading after a joint disclosure.
The A and W coordinates may be dependent even with all the side
information. The chain rule evaluates the A entropy conditional on W. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {X : Ω → V} {Y : Ω → W}

theorem product (Q : Measure V) (R : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [StandardBorelSpace W] [Nonempty W]
    (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y) :
    givenD μ L (fun z => (X z,Y z)) (Q.prod R) =
      givenD μ L X Q + givenD μ (fun z => (L z,X z)) Y R := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let P := μ.map (fun z => ((L z,X z),Y z))
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff ((hl.prodMk hx).prodMk hy).aemeasurable).mpr inferInstance
  have he := kl_rearrange P (((μ.map L).prod Q).prod R) MeasurableEquiv.prodAssoc
  rw [Measure.prodAssoc_prod,LowDisintegrate.chain P,LowDisintegrate.conditionalKL_eq] at he
  unfold P at he
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hl.prodMk hx).prodMk hy),
    Measure.fst_map_prodMk (hl.prodMk hx) hy] at he
  exact he.symm

theorem flip_given (Q : Measure V) [IsProbabilityMeasure Q]
    (hl : Measurable L) (hx : Measurable X) :
    givenD μ L X Q = klDiv (μ.map (fun z => (X z,L z))) (Q.prod (μ.map L)) := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (L z,X z))) :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hx).aemeasurable).mpr inferInstance
  rw [givenD,← HeatShift.swap,Measure.prod_swap,Measure.map_map measurable_swap (hl.prodMk hx)]
  rfl

theorem marginal_cost [StandardBorelSpace U] [Nonempty U]
    (Q : Measure V) [IsProbabilityMeasure Q] (hl : Measurable L) (hx : Measurable X) :
    givenD μ L X Q = klDiv (μ.map X) Q + mi μ L X := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (X z,L z))) :=
    (Measure.isProbabilityMeasure_map_iff (hx.prodMk hl).aemeasurable).mpr inferInstance
  rw [mi,flip_given μ Q hl hx,flip_given μ (μ.map X) hl hx,ListIndex.chain,ListIndex.info,
    Measure.fst_map_prodMk hx hl]

variable {m n : ℕ}

def pairH (μ : Measure Ω) (X : Ω → Space m) (Y : Ω → Space n) (p q : ℝ) :=
  (m*log p + (∫ ω, ‖X ω‖^2 ∂μ)/p - m) +
    (n*log q + (∫ ω, ‖Y ω‖^2 ∂μ)/q - n) -
    2 * (klDiv (μ.map (fun ω => (X ω,Y ω))) ((normal m p).prod (normal n q))).toReal

theorem pair_chain [StandardBorelSpace U] [Nonempty U]
    {X : Ω → Space m} {Y : Ω → Space n} {p q : ℝ}
    (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y)
    (hj : klDiv (μ.map (fun ω => (X ω,Y ω))) ((normal m p).prod (normal n q)) ≠ ∞)
    (hi : mi μ L (fun ω => (X ω,Y ω)) ≠ ∞) :
    givenD μ L X (normal m p) ≠ ∞ ∧
    conditionalKL μ Y (fun z => (L z,X z)) q ≠ ∞ ∧
    pairH μ X Y p q - 2 * (mi μ L (fun ω => (X ω,Y ω))).toReal =
      sideH μ L X p + conditionalH μ Y (fun z => (L z,X z)) q := by
  have he := product μ (normal m p) (normal n q) hl hx hy
  rw [marginal_cost μ _ hl (hx.prodMk hy),flip_given μ (normal n q) (hl.prodMk hx) hy] at he
  have hf₀ : givenD μ L X (normal m p) + conditionalKL μ Y (fun z => (L z,X z)) q ≠ ∞ :=
    he.symm.trans_ne (ENNReal.add_ne_top.mpr ⟨hj,hi⟩)
  have hf := ENNReal.add_ne_top.mp hf₀
  have hr := congrArg ENNReal.toReal he
  erw [ENNReal.toReal_add hj hi, ENNReal.toReal_add hf.1 hf.2] at hr
  refine ⟨hf.1,hf.2,?_⟩
  unfold pairH sideH conditionalH
  linarith only [hr]

theorem conditional_assoc {B : Type} [MeasurableSpace B] {A : Ω → B} {Z : Ω → Space n}
    (p : ℝ) (hl : Measurable L) (hx : Measurable X) (ha : Measurable A) (hz : Measurable Z) :
    conditionalKL μ Z (fun z => ((L z,X z),A z)) p =
      conditionalKL μ Z (fun z => (L z,X z,A z)) p := by
  have h := givenD_assoc μ (normal n p) hl hx ha hz
  rw [flip_given μ _ ((hl.prodMk hx).prodMk ha) hz,
    flip_given μ _ (hl.prodMk (hx.prodMk ha)) hz] at h
  exact h

theorem recenter [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace V] [Nonempty V]
    {C : Ω → V} {A : Ω → Space n} {B : Ω → Space m} {D : U × V × Space m → Space n}
    {g P : ℝ}
    (hg : 0 < g) (hp : 0 < P) (hl : Measurable L) (hc : Measurable C)
    (ha : Measurable A) (hb : Measurable B) (hd : Measurable D)
    (ha' : MemLp A 2 μ) (hd' : MemLp (fun ω => D (L ω,C ω,B ω)) 2 μ)
    (hj : klDiv (μ.map (fun ω => (B ω,A ω))) ((normal m g).prod (normal n g)) ≠ ∞)
    (hi : mi μ L (fun ω => (B ω,A ω)) ≠ ∞)
    {K : ℝ≥0∞} (hk : K ≠ ∞)
    (hcost : mi μ (fun ω => (L ω,C ω)) (fun ω => (B ω,A ω)) ≤
      mi μ L (fun ω => (B ω,A ω)) + K) :
    let S := fun ω => (L ω,C ω,B ω)
    let X' := fun ω => A ω + D (S ω)
    givenD μ (fun ω => (L ω,C ω)) B (normal m g) ≠ ∞ ∧
    conditionalKL μ X' S P ≠ ∞ ∧
    pairH μ B A g g - 2 * (mi μ L (fun ω => (B ω,A ω))).toReal ≤
      sideH μ (fun ω => (L ω,C ω)) B g + conditionalH μ X' S P + 2*K.toReal := by
  intro S X'
  have hs : Measurable S := hl.prodMk (hc.prodMk hb)
  have hf := ENNReal.add_ne_top.mpr ⟨hi,hk⟩
  have h := ENNReal.toReal_mono hf hcost
  rw [ENNReal.toReal_add hi hk] at h
  obtain ⟨hg',hA,he⟩ := pair_chain μ (hl.prodMk hc) hb ha hj (ne_top_of_le_ne_top hf hcost)
  have hu := conditional_assoc μ g hl hc hb ha
  rw [hu] at hA
  have ht := conditionalH_translate hp hg hs ha hd ha' hd' hA
  have hv : conditionalH μ A (fun z => ((L z,C z),B z)) g = conditionalH μ X' S P := by
    refine Eq.trans ?_ ht.symm
    rw [conditionalH,conditionalH,hu]
  rw [hv] at he
  exact ⟨hg',conditionalKL_translate_finite hp hg hs ha hd ha' hd' hA,by linarith only [he,h]⟩

end Six.OutputSecond
