import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Convex.Integral
import Letters.Entropy
import Letters.Quantize

/-!
For fixed finite input alphabets, Gaussian output entropy is continuous all
the way to the simplex boundary. At each output we compare the density with
the largest component there. This gives one integrable bound for all weights.
We then coarsen the two labels independently as in the short-letter reduction.
-/

noncomputable section

namespace Letters.FiniteLabels
open MeasureTheory Filter Finset
open scoped Topology MeasureTheory

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Probability vectors in the ambient space of weights. -/
def laws (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem simplex_subset [DecidableEq ι] : Quantize.simplex ι ⊆ laws ι := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    constructor
    · intro j
      simp only [Quantize.atom, Pi.single_apply]
      split <;> norm_num
    · simp [Quantize.atom]
  · intro p hp q hq a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hp.2, hq.2, mul_one, hab]

private def unitLaw : Entropy.Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private def component (a : E) := Entropy.pdf unitLaw (fun _ => a)

/-- The density of the output for a mixture of translates of unit Gaussian noise. -/
def density (x : ι → E) (p : ι → ℝ) (y : E) : ℝ :=
  ∑ i, p i * component (x i) y

theorem density_eq (x : ι → E) (p : Entropy.Law ι) :
    density x p.prob = Entropy.pdf p x := by
  funext y
  unfold density Entropy.pdf Score.density
  refine sum_congr rfl fun i _ => ?_
  simp only [component, Entropy.pdf, Score.density, Fintype.sum_unique, Score.component,
    Entropy.weight, unitLaw, ← mul_assoc, ← mul_div_assoc, mul_one]

theorem density_pos (x : ι → E) {p : ι → ℝ} (hp : p ∈ laws ι) (y : E) :
    0 < density x p y := by
  let q : Entropy.Law ι := ⟨p, hp.1, hp.2⟩
  change 0 < density x q.prob y
  rw [density_eq]
  exact Entropy.pdf_pos _ _ _

private theorem entropy_bound {p u : ℝ} (hp : 0 < p) (hu : p ≤ u) :
    ‖p * -Real.log p‖ ≤ ‖u * -Real.log u‖ + u := by
  have hu' := hp.trans_le hu
  have ha : |p * -Real.log u| ≤ |u * -Real.log u| := by
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hu']
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hlo := mul_le_mul_of_nonneg_left (Real.log_le_log hp hu) hp.le
  have hhi := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hu' hp)) hp.le
  rw [Real.log_div hu'.ne' hp.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at hhi
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (p * -Real.log u)],
    by linarith [le_abs_self (p * -Real.log u)]⟩

private def envelope (x : ι → E) (y : E) : ℝ :=
  ∑ i, (‖component (x i) y * -Real.log (component (x i) y)‖ + component (x i) y)

private theorem envelope_bound (x : ι → E) {p : ι → ℝ} (hp : p ∈ laws ι) (y : E) :
    ‖density x p y * -Real.log (density x p y)‖ ≤ envelope x y := by
  have hn : (univ : Finset ι).Nonempty := by
    by_contra! h
    have := hp.2
    simp [h] at this
  obtain ⟨j, hj, hmax⟩ := exists_max_image univ (fun i => component (x i) y) hn
  have hm : density x p y ≤ component (x j) y := by
    calc
      _ ≤ ∑ i, p i * component (x j) y :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hp.1 i)
      _ = _ := by rw [← sum_mul, hp.2, one_mul]
  refine (entropy_bound (density_pos x hp y) hm).trans ?_
  exact single_le_sum (f := fun i =>
    ‖component (x i) y * -Real.log (component (x i) y)‖ + component (x i) y)
    (fun i _ => add_nonneg (norm_nonneg _) (Entropy.pdf_pos unitLaw (fun _ => x i) y).le) hj

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_envelope (x : ι → E) : Integrable (envelope x) :=
  integrable_finsetSum univ fun i _ =>
    (Entropy.integrable_pdf_loss unitLaw (fun _ => x i) (fun _ => x i)).norm.add
      (Entropy.integrable_pdf unitLaw (fun _ => x i))

/-- The extension to ambient weights allows ordinary continuity on a set. -/
def entropy (x : ι → E) (p : ι → ℝ) : ℝ :=
  ∫ y, density x p y * -Real.log (density x p y)

theorem entropy_eq (x : ι → E) (p : Entropy.Law ι) :
    entropy x p.prob = Entropy.entropy p x := by
  rw [entropy, density_eq]
  rfl

theorem continuousOn_entropy (x : ι → E) : ContinuousOn (entropy x) (laws ι) := by
  refine continuousOn_of_dominated (F := fun p y => density x p y * -Real.log (density x p y))
    ?_ (fun _ hp => Eventually.of_forall (envelope_bound x hp)) (integrable_envelope x) ?_
  · intro p hp
    let q : Entropy.Law ι := ⟨p, hp.1, hp.2⟩
    change AEStronglyMeasurable (fun y =>
      density x q.prob y * -Real.log (density x q.prob y)) volume
    rw [density_eq]
    exact (Entropy.integrable_pdf_loss q x x).aestronglyMeasurable
  · filter_upwards with y
    have hc : Continuous (fun p => density x p y) := by unfold density; fun_prop
    exact hc.continuousOn.mul (hc.continuousOn.log (fun _ hp => (density_pos x hp y).ne')).neg

theorem entropy_translation (x : ι → E) (p : ι → ℝ) (a : E) :
    entropy (fun i => x i - a) p = entropy x p := by
  have he (y : E) : density (fun i => x i - a) p y = density x p (y + a) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [component, Entropy.pdf, Score.density, Score.component,
      show y - (x i - a) = y + a - x i by abel]
  unfold entropy
  simp_rw [he]
  exact integral_add_right_eq_self (fun y => density x p y * -Real.log (density x p y)) a

/-- Product weights for two independent finite inputs. -/
def joint (w : (ι → ℝ) × (κ → ℝ)) (ij : ι × κ) : ℝ := w.1 ij.1 * w.2 ij.2

theorem joint_mem {p : ι → ℝ} {q : κ → ℝ} (hp : p ∈ laws ι) (hq : q ∈ laws κ) :
    joint (p, q) ∈ laws (ι × κ) := by
  refine ⟨fun ij => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint, ← mul_sum, hq.2, mul_one, hp.2]

/-- x includes both gains and can be any table of noiseless received values. -/
def pairEntropy (x : ι × κ → E) (w : (ι → ℝ) × (κ → ℝ)) : ℝ := entropy x (joint w)

variable {Ω : Type*} {M N m k : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

section Rows

/-- With the first user as desired signal and the second as interference,
the flags specify which labels are given in the first entropy. The pairs
(true,true), (false,true), (true,false), (false,false) represent a,b,c,d
respectively. The second entropy always uses the interferer's conditional law.
Both signal tables already include the gains. -/
def row (x : ι → E) (z : κ → E) (p : ι → ℝ) (q : κ → ℝ) (u v : Bool)
    (w : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  (2 / (Module.finrank ℝ E : ℝ)) *
    (pairEntropy (fun ij => x ij.1 + z ij.2)
      (if u then w.1 else p, if v then w.2 else q) - entropy z w.2)

theorem row_translation (x : ι → E) (z : κ → E) (a b : E)
    (p : ι → ℝ) (q : κ → ℝ) (u v : Bool) :
    row (fun i => x i - a) (fun j => z j - b) p q u v = row x z p q u v := by
  funext w
  have he : (fun ij : ι × κ => (x ij.1 - a) + (z ij.2 - b)) =
      (fun ij => (x ij.1 + z ij.2) - (a + b)) := by funext ij; abel
  unfold row pairEntropy
  rw [he, entropy_translation (fun ij : ι × κ => x ij.1 + z ij.2), entropy_translation z]

variable [DecidableEq ι] [DecidableEq κ]

theorem continuousOn_pairEntropy (x : ι × κ → E) :
    ContinuousOn (pairEntropy x) (Quantize.simplex ι ×ˢ Quantize.simplex κ) := by
  have hc : Continuous (joint (ι := ι) (κ := κ)) := by unfold joint; fun_prop
  exact (continuousOn_entropy x).comp hc.continuousOn fun _ hw =>
    joint_mem (simplex_subset hw.1) (simplex_subset hw.2)

theorem continuousOn_row (x : ι → E) (z : κ → E) {p : ι → ℝ} {q : κ → ℝ}
    (hp : p ∈ Quantize.simplex ι) (hq : q ∈ Quantize.simplex κ) (u v : Bool) :
    ContinuousOn (row x z p q u v) (Quantize.simplex ι ×ˢ Quantize.simplex κ) := by
  let select := fun w : (ι → ℝ) × (κ → ℝ) =>
    (if u then w.1 else p, if v then w.2 else q)
  have hc : Continuous select := by cases u <;> cases v <;> dsimp [select] <;> fun_prop
  have hs : Set.MapsTo select (Quantize.simplex ι ×ˢ Quantize.simplex κ)
      (Quantize.simplex ι ×ˢ Quantize.simplex κ) := by
    intro w hw
    exact ⟨by dsimp [select]; split; exacts [hw.1, hp],
      by dsimp [select]; split; exacts [hw.2, hq]⟩
  exact continuousOn_const.mul
    (((continuousOn_pairEntropy (fun ij : ι × κ => x ij.1 + z ij.2)).comp hc.continuousOn hs).sub
      ((continuousOn_entropy z).comp continuous_snd.continuousOn fun _ hw => simplex_subset hw.2))

variable [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {A : Ω → ι} {B : Ω → κ}

/-- The output entropy term with both labels given converges under the two
finite coarsenings. The mixture uses the two conditional marginals as a product. -/
theorem tendsto_pairEntropy [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hk : k ≤ mΩ)
    (hA : Measurable A) (hB : Measurable B) (x : ι × κ → E) :
    Tendsto (fun n => ∫ ω, pairEntropy x
      (μ[Quantize.atom ∘ A | Quantize.coarse μ m (Quantize.atom ∘ A) n] ω,
       μ[Quantize.atom ∘ B | Quantize.coarse μ k (Quantize.atom ∘ B) n] ω) ∂μ) atTop
      (𝓝 (∫ ω, pairEntropy x
        (μ[Quantize.atom ∘ A | m] ω, μ[Quantize.atom ∘ B | k] ω) ∂μ)) :=
  Quantize.finite_label_limit hm hk hA hB (continuousOn_pairEntropy x)

variable [IsProbabilityMeasure μ]

def prior (μ : Measure Ω) (A : Ω → ι) := ∫ ω, Quantize.atom (A ω) ∂μ

theorem prior_mem (hA : Measurable A) : prior μ A ∈ Quantize.simplex ι := by
  have hi : Integrable (Quantize.atom ∘ A) μ := Integrable.of_finite.comp_measurable hA
  refine (convex_convexHull ℝ _).integral_mem
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed ?_
    hi
  exact Eventually.of_forall fun ω => subset_convexHull _ _ (Set.mem_range_self (A ω))

/-- The expected entropy difference for one doubled rate bound. -/
def expectedRow (μ : Measure Ω) (m k : MeasurableSpace Ω) (A : Ω → ι) (B : Ω → κ)
    (x : ι → E) (z : κ → E) (u v : Bool) :=
  ∫ ω, row x z (prior (mΩ := mΩ) μ A) (prior (mΩ := mΩ) μ B) u v
    (μ[Quantize.atom ∘ A | m] ω, μ[Quantize.atom ∘ B | k] ω) ∂μ

theorem tendsto_expectedRow (hm : m ≤ mΩ) (hk : k ≤ mΩ)
    (hA : Measurable A) (hB : Measurable B) (x : ι → E) (z : κ → E) (u v : Bool) :
    Tendsto (fun n => expectedRow μ (Quantize.coarse μ m (Quantize.atom ∘ A) n)
      (Quantize.coarse μ k (Quantize.atom ∘ B) n) A B x z u v) atTop
      (𝓝 (expectedRow μ m k A B x z u v)) :=
  Quantize.finite_label_limit hm hk hA hB
    (continuousOn_row x z (prior_mem (μ := μ) hA) (prior_mem (μ := μ) hB) u v)

end Rows

section Product

open ProbabilityTheory

/-- To identify a conditional expectation on the join, it suffices to
test its integrals on intersections of the two kinds of label events. -/
private theorem test_rectangles {f g : Ω → ℝ} (hm : m ≤ mΩ) (hk : k ≤ mΩ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s t, MeasurableSet[m] s → MeasurableSet[k] t →
      ∫ ω in s ∩ t, f ω ∂μ = ∫ ω in s ∩ t, g ω ∂μ) :
    ∀ u, MeasurableSet[m ⊔ k] u → ∫ ω in u, f ω ∂μ = ∫ ω in u, g ω ∂μ := by
  let R : Set (Set Ω) :=
    {u | ∃ s t, MeasurableSet[m] s ∧ MeasurableSet[k] t ∧ u = s ∩ t}
  have he : m ⊔ k = MeasurableSpace.generateFrom R := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact fun s hs => MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, .univ, (Set.inter_univ _).symm⟩
    · exact fun t ht => MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, t, .univ, ht, (Set.univ_inter _).symm⟩
    · rintro _ ⟨s, t, hs, ht, rfl⟩
      exact (show MeasurableSet[m ⊔ k] s from (le_sup_left : m ≤ m ⊔ k) _ hs).inter
        ((le_sup_right : k ≤ m ⊔ k) _ ht)
  have hpi : IsPiSystem R := by
    rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨s', t', hs', ht', rfl⟩ _
    exact ⟨s ∩ s', t ∩ t', hs.inter hs', ht.inter ht', Set.inter_inter_inter_comm _ _ _ _⟩
  have hall : (∫ ω, f ω ∂μ) = ∫ ω, g ω ∂μ := by
    simpa using h Set.univ Set.univ .univ .univ
  have hmk := sup_le hm hk
  refine MeasurableSpace.induction_on_inter he hpi (by simp) ?_ ?_ ?_
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact h s t hs ht
  · intro s hs ih
    rw [setIntegral_compl (hmk s hs) hf, setIntegral_compl (hmk s hs) hg, ih, hall]
  · intro s hd hs ih
    rw [integral_iUnion (fun i => hmk _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i => hmk _ (hs i)) hd hg.integrableOn]
    exact tsum_congr ih

variable {f g : Ω → ℝ}

private theorem of_indep (hi : Indep M N μ) (hf : Measurable[M] f) (hg : Measurable[N] g) :
    IndepFun f g μ :=
  (IndepFun_iff _ _ _).mpr fun s t hs ht =>
    (Indep_iff _ _ _).mp hi s t (hf.comap_le _ hs) (hg.comap_le _ ht)

private theorem integral_rectangle (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ)
    (hf : Measurable[M] f) (hg : Measurable[N] g)
    {s t : Set Ω} (hs : MeasurableSet[M] s) (ht : MeasurableSet[N] t) :
    (∫ ω in s ∩ t, (f * g) ω ∂μ) = (∫ ω in s, f ω ∂μ) * ∫ ω in t, g ω ∂μ := by
  have hfi := hf.indicator hs
  have hgi := hg.indicator ht
  have he : (s ∩ t).indicator (f * g) = s.indicator f * t.indicator g := by
    funext ω
    by_cases h : ω ∈ s <;> by_cases h' : ω ∈ t <;> simp [h, h']
  rw [← integral_indicator ((hM _ hs).inter (hN _ ht)), he, ← integral_indicator (hM _ hs),
    ← integral_indicator (hN _ ht)]
  exact (of_indep hi hfi hgi).integral_mul_eq_mul_integral
    (hfi.mono hM le_rfl).aestronglyMeasurable (hgi.mono hN le_rfl).aestronglyMeasurable

/-- M and N contain the full information of the separate users. Conditioning on
any smaller label fields m and k factors the joint conditional expectation. -/
theorem conditional_factor [IsFiniteMeasure μ]
    (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ) (hm : m ≤ M) (hk : k ≤ N)
    (hf : Measurable[M] f) (hg : Measurable[N] g) (hfi : Integrable f μ) (hgi : Integrable g μ) :
    μ[f | m] * μ[g | k] =ᵐ[μ] μ[f * g | m ⊔ k] := by
  have hfm : Measurable[m] (μ[f | m]) := stronglyMeasurable_condExp.measurable
  have hgk : Measurable[k] (μ[g | k]) := stronglyMeasurable_condExp.measurable
  have hfM := hfm.mono hm le_rfl
  have hgN := hgk.mono hk le_rfl
  have h₁ := (of_indep hi hfM hgN).integrable_mul integrable_condExp integrable_condExp
  have h₂ := (of_indep hi hf hg).integrable_mul hfi hgi
  refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le (hm.trans hM) (hk.trans hN)) h₂
    (fun _ _ _ => h₁.integrableOn) (fun u hu _ => ?_)
    (Measurable.aestronglyMeasurable
      ((hfm.mono le_sup_left le_rfl).mul (hgk.mono le_sup_right le_rfl)))
  refine test_rectangles (hm.trans hM) (hk.trans hN) h₁ h₂ ?_ u hu
  intro s t hs ht
  rw [integral_rectangle hM hN hi hfM hgN (hm s hs) (hk t ht),
    integral_rectangle hM hN hi hf hg (hm s hs) (hk t ht),
    setIntegral_condExp (hm.trans hM) hfi hs, setIntegral_condExp (hk.trans hN) hgi ht]

variable [DecidableEq ι] [DecidableEq κ] [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {A : Ω → ι} {B : Ω → κ} [IsProbabilityMeasure μ]

/-- At the original or coarsened labels, the conditional joint law of the
letters is the product of the individual conditional laws. -/
theorem conditional_joint
    (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ) (hm : m ≤ M) (hk : k ≤ N)
    (hA : Measurable[M] A) (hB : Measurable[N] B) :
    (fun ω => joint (μ[Quantize.atom ∘ A | m] ω, μ[Quantize.atom ∘ B | k] ω)) =ᵐ[μ]
      μ[Quantize.atom ∘ (fun ω => (A ω, B ω)) | m ⊔ k] := by
  have ha := hA.mono hM le_rfl
  have hb := hB.mono hN le_rfl
  suffices hh : ∀ᵐ ω ∂μ, ∀ ij : ι × κ,
      joint (μ[Quantize.atom ∘ A | m] ω, μ[Quantize.atom ∘ B | k] ω) ij =
      μ[Quantize.atom ∘ (fun ω => (A ω, B ω)) | m ⊔ k] ω ij from
    hh.mono fun _ h => funext h
  refine ae_all_iff.mpr ?_
  rintro ⟨i, j⟩
  let f := {ω | A ω = i}.indicator fun _ => (1 : ℝ)
  let g := {ω | B ω = j}.indicator fun _ => (1 : ℝ)
  have he : f * g = {ω | (A ω, B ω) = (i, j)}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : A ω = i <;> by_cases h' : B ω = j <;> simp [f, g, h, h']
  have hf : Measurable[M] f := measurable_const.indicator (hA (measurableSet_singleton i))
  have hg : Measurable[N] g := measurable_const.indicator (hB (measurableSet_singleton j))
  have hc := conditional_factor hM hN hi hm hk hf hg
    ((integrable_const _).indicator (ha (measurableSet_singleton i)))
    ((integrable_const _).indicator (hb (measurableSet_singleton j)))
  rw [he] at hc
  filter_upwards [Quantize.atom_condExp (μ := μ) (m := m) ha i,
    Quantize.atom_condExp (μ := μ) (m := k) hb j,
    Quantize.atom_condExp (μ := μ) (m := m ⊔ k) (ha.prodMk hb) (i, j), hc]
    with ω h₁ h₂ h₃ h₄
  exact (congrArg₂ (· * ·) h₁ h₂).trans (h₄.trans h₃.symm)

omit [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSingletonClass ι]
    [MeasurableSingletonClass κ] [DecidableEq κ] in
theorem known_input_entropy (x : ι → E) (z : κ → E) (i : ι) (q : κ → ℝ) :
    pairEntropy (fun ij => x ij.1 + z ij.2) (Quantize.atom i, q) = entropy z q := by
  have he : density (fun ij : ι × κ => x ij.1 + z ij.2) (joint (Quantize.atom i, q)) =
      density (fun j => z j - -x i) q := by
    funext y
    rw [density, Fintype.sum_prod_type, sum_eq_single i]
    · simp [density, joint, Quantize.atom, sub_neg_eq_add, add_comm]
    · intro a _ ha
      simp [joint, Quantize.atom, ha]
    · simp
  unfold pairEntropy entropy
  rw [he]
  exact entropy_translation z q (-x i)

/-- Omit a label by conditioning on the trivial σ-algebra. -/
abbrev givenLabel (b : Bool) (m : MeasurableSpace Ω) : MeasurableSpace Ω :=
  if b then m else ⊥

omit mΩ in
private theorem givenLabel_le (u : Bool) (m : MeasurableSpace Ω) : givenLabel u m ≤ m := by
  cases u <;> simp [givenLabel]

omit [MeasurableSingletonClass ι] [MeasurableSpace ι] in
private theorem selected_prior (A : Ω → ι) (u : Bool) (ω : Ω) :
    μ[Quantize.atom ∘ A | givenLabel u m] ω =
      if u then μ[Quantize.atom ∘ A | m] ω else prior μ A := by
  cases u
  · simp only [givenLabel, Bool.false_eq_true, ite_false, condExp_bot]
    rfl
  · rfl

/-- This version uses the actual conditional joint probabilities in both
terms. The first term conditions on the selected labels. The second always
knows the desired letter and the other user's label, and keeps the desired
user's label exactly when the first term had it. -/
def jointRow (μ : Measure Ω) (m k : MeasurableSpace Ω) (A : Ω → ι) (B : Ω → κ)
    (x : ι → E) (z : κ → E) (u v : Bool) : ℝ :=
  let e := entropy (fun ij : ι × κ => x ij.1 + z ij.2)
  let Y := Quantize.atom ∘ (fun ω => (A ω, B ω))
  ∫ ω, (2 / (Module.finrank ℝ E : ℝ)) *
    (e (μ[Y | givenLabel u m ⊔ givenLabel v k] ω) -
      e (μ[Y | (MeasurableSpace.comap A inferInstance ⊔ givenLabel u m) ⊔ k] ω)) ∂μ

theorem jointRow_eq
    (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ) (hm : m ≤ M) (hk : k ≤ N)
    (hA : Measurable[M] A) (hB : Measurable[N] B)
    (x : ι → E) (z : κ → E) (u v : Bool) :
    jointRow μ m k A B x z u v = expectedRow μ m k A B x z u v := by
  have hm' := (givenLabel_le u m).trans hm
  have hk' := (givenLabel_le v k).trans hk
  let d := MeasurableSpace.comap A inferInstance ⊔ givenLabel u m
  let : MeasurableSpace Ω := mΩ
  have hd : d ≤ M := sup_le hA.comap_le hm'
  have ha : Measurable[d] A := Measurable.of_comap_le le_sup_left
  have hai : Integrable (Quantize.atom ∘ A) μ :=
    Integrable.of_finite.comp_measurable (hA.mono hM le_rfl)
  have he : μ[Quantize.atom ∘ A | d] = Quantize.atom ∘ A :=
    condExp_of_stronglyMeasurable (hd.trans hM)
      ((measurable_of_finite Quantize.atom).comp ha).stronglyMeasurable hai
  have h₁ := conditional_joint hM hN hi hm' hk' hA hB
  have h₂ := conditional_joint hM hN hi hd hk hA hB
  rw [he] at h₂
  unfold jointRow expectedRow
  dsimp only
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with ω ho hc
  rw [← ho, ← hc, selected_prior, selected_prior]
  unfold row pairEntropy
  rw [show entropy (fun ij : ι × κ => x ij.1 + z ij.2)
      (joint ((Quantize.atom ∘ A) ω, μ[Quantize.atom ∘ B | k] ω)) =
      entropy z (μ[Quantize.atom ∘ B | k] ω) from known_input_entropy x z (A ω) _]

/-- All four doubled entropy differences converge for the same two finite
label sequences. Swap the users and their signal tables for receiver two. -/
theorem tendsto_jointRow
    (hM : M ≤ mΩ) (hN : N ≤ mΩ) (hi : Indep M N μ) (hm : m ≤ M) (hk : k ≤ N)
    (hA : Measurable[M] A) (hB : Measurable[N] B)
    (x : ι → E) (z : κ → E) (u v : Bool) :
    Tendsto (fun n => jointRow μ (Quantize.coarse μ m (Quantize.atom ∘ A) n)
      (Quantize.coarse μ k (Quantize.atom ∘ B) n) A B x z u v) atTop
      (𝓝 (jointRow μ m k A B x z u v)) := by
  rw [jointRow_eq hM hN hi hm hk hA hB]
  refine (tendsto_expectedRow (μ := μ) (hm.trans hM) (hk.trans hN)
    (hA.mono hM le_rfl) (hB.mono hN le_rfl) x z u v).congr' ?_
  filter_upwards with n
  exact (jointRow_eq hM hN hi (le_trans (Quantize.coarse_le n) hm)
    (le_trans (Quantize.coarse_le n) hk) hA hB x z u v).symm

/-- For any label, the continuous entropy of the conditional mixture is
integrable, since the finite conditional law lies in a compact simplex. -/
theorem integrable_conditional (hm : m ≤ mΩ) (hA : Measurable A) (x : ι → E) :
    Integrable (fun ω => entropy x (μ[Quantize.atom ∘ A | m] ω)) μ := by
  let P := μ[Quantize.atom ∘ A | m]
  have hP : Measurable P := (stronglyMeasurable_condExp.mono hm).measurable
  have hc : IsCompact (Quantize.simplex ι) := (Set.finite_range _).isCompact_convexHull ℝ
  have hi : Integrable (Quantize.atom ∘ A) μ := Integrable.of_finite.comp_measurable hA
  have hmP : ∀ᵐ p ∂μ.map P, p ∈ Quantize.simplex ι := by
    refine (ae_map_iff hP.aemeasurable hc.measurableSet).mpr ?_
    exact (convex_convexHull ℝ _).condExp_mem hm hi hc.isClosed
      (Eventually.of_forall fun ω => subset_convexHull _ _ (Set.mem_range_self (A ω)))
  have he : IntegrableOn (entropy x) (Quantize.simplex ι) (μ.map P) :=
    ((continuousOn_entropy x).mono simplex_subset).integrableOn_compact hc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmP] at he
  exact he.comp_measurable hP

/-- Write a doubled row as the difference of the two finite conditional
differential entropies. This identity itself uses no independence. -/
theorem jointRow_split (hm : m ≤ mΩ) (hk : k ≤ mΩ)
    (hA : Measurable A) (hB : Measurable B) (x : ι → E) (z : κ → E) (u v : Bool) :
    let e := entropy (fun ij : ι × κ => x ij.1 + z ij.2)
    let Y := Quantize.atom ∘ (fun ω => (A ω, B ω))
    jointRow μ m k A B x z u v = (2 / (Module.finrank ℝ E : ℝ)) *
      ((∫ ω, e (μ[Y | givenLabel u m ⊔ givenLabel v k] ω) ∂μ) -
       (∫ ω, e (μ[Y | (MeasurableSpace.comap A inferInstance ⊔ givenLabel u m) ⊔ k] ω) ∂μ)) := by
  have hm' := (givenLabel_le u m).trans hm
  have hk' := (givenLabel_le v k).trans hk
  let y := fun ij : ι × κ => x ij.1 + z ij.2
  have h₁ := integrable_conditional (μ := μ) (sup_le hm' hk') (hA.prodMk hB) y
  have h₂ := integrable_conditional (μ := μ) (sup_le (sup_le hA.comap_le hm') hk)
    (hA.prodMk hB) y
  unfold jointRow
  dsimp only
  rw [integral_const_mul, integral_sub h₁ h₂]

end Product
end Letters.FiniteLabels
