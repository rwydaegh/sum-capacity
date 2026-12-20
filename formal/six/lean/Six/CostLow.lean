import Six.LowTransport
import Six.NoisyConditional

/-! # Couplings on the common low coordinates

All joint laws put the side observation first. The information and
divergence controls below are in doubled nats, so an upper bound R
on the doubled quantity gives a bound of R/2 on Mathlib's KL. -/
noncomputable section

namespace Six.CostLow

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
open GaussianInputs LowTransport
open scoped ENNReal ProbabilityTheory

variable {m n : ℕ} {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

def info (μ : Measure (A × Space m)) := klDiv μ (μ.fst.prod μ.snd)

def divergence (μ : Measure (A × Space m)) (v : ℝ) :=
  klDiv μ (μ.fst.prod (normal m v))

/-- The extra cost of prescribing the reference variance on the low
coordinates depends only on the marginal of those coordinates. -/
theorem split [StandardBorelSpace A] [Nonempty A] (μ : Measure (A × Space m))
    [IsProbabilityMeasure μ] (v : ℝ) :
    divergence μ v = klDiv μ.snd (normal m v) + info μ := by
  unfold divergence info
  rw [← HeatShift.swap μ (μ.fst.prod (normal m v)), ← HeatShift.swap μ (μ.fst.prod μ.snd),
    Measure.prod_swap, Measure.prod_swap, ListIndex.chain (μ.map Prod.swap) (normal m v) μ.fst,
    ListIndex.info, Measure.fst_map_swap]

theorem change_side [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B] [Nonempty B]
    {μ : Measure (A × Space m)} {ν : Measure (B × Space m)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {E : ℝ≥0∞}
    (h : μ.snd = ν.snd) (hi : info μ ≤ info ν + E) (v : ℝ) :
    divergence μ v ≤ divergence ν v + E := by
  rw [split, split, h, add_assoc]
  exact add_le_add le_rfl hi

/-- The first comparison changes the side information at heat one.
The second changes it at the upper heat. Between the two comparisons,
the heat flow bounds the drop in relative entropy. -/
theorem compare [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace C] [Nonempty C]
    {ρ : Measure (A × Space m)} {σ τ : Measure (B × Space m)} {υ : Measure (C × Space m)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure υ] {v w T i j r : ℝ}
    (h₁ : ρ.snd = σ.snd) (h₂ : τ.snd = υ.snd)
    (hi : info ρ ≤ info σ + ENNReal.ofReal (i/2))
    (hj : info τ ≤ info υ + ENNReal.ofReal (j/2))
    (hd : divergence σ v ≤ divergence τ w + ENNReal.ofReal (r/2))
    (ht : divergence υ w ≤ ENNReal.ofReal (T/2))
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hr0 : 0 ≤ r) (ht0 : 0 ≤ T) :
    divergence ρ v ≤ ENNReal.ofReal ((T+j+r+i)/2) := by
  have hc := (change_side h₂ hj w).trans (add_le_add ht le_rfl)
  have he := hd.trans (add_le_add hc le_rfl)
  refine ((change_side h₁ hi v).trans (add_le_add he le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Space n × W} {U : Ω → Space m}
    {v CL E : ℝ}

/-- The new coordinates are the common low Gaussian and the minimizing
Gaussian for the first observation. The latter is drawn using X alone. -/
abbrev Sample (Ω : Type) (m n : ℕ) := (Ω × Space m) × Space n

def projection (X : Ω → Space n × W) (z : Sample Ω m n) := (X z.1.1,z.2)

structure Joined (P : Measure Ω) (X : Ω → Space n × W) (U : Ω → Space m)
    (v CL E : ℝ) where
  law : Measure (Sample Ω m n)
  prob : IsProbabilityMeasure law
  kernels : ∃ (L : Kernel Ω (Space m)) (K : Kernel (Space n × W) (Space n))
    (hx : Measurable (fun z : Ω × Space m => X z.1)),
    IsMarkovKernel L ∧ IsMarkovKernel K ∧
      law = (P ⊗ₘ L) ⊗ₘ K.comap (fun z => X z.1) hx
  original : MeasurePreserving (fun z => z.1.1) law P
  low : MeasurePreserving (fun z => (X z.1.1,z.1.2)) law ((P.map X).prod (normal m CL))
  product : MeasurePreserving (fun z => (((X z.1.1).2,z.2),z.1.2))
    law (((P.map X).snd.prod (normal n v)).prod (normal m CL))
  plan : Optimal (P.map X) (normal n v) (law.map (projection X))
  low_integrable : Integrable (fun z => ‖U z.1.1 - z.1.2‖^2) law
  low_cost : (∫ z, ‖U z.1.1 - z.1.2‖^2 ∂law) ≤ CL*E

attribute [instance] Joined.prob

variable [TopologicalSpace W] [PolishSpace W] [BorelSpace W]

set_option maxHeartbeats 450000 in
/-- First append a Gaussian independent of the entire observation X.
Then draw the minimizing Gaussian using only X. This preserves the
low-coordinate cost and gives the joint product law. -/
theorem join (hX : Measurable X) (hU : Measurable U)
    (hi : Integrable (fun ω => ‖(X ω).1‖^2) P) (v : ℝ) (hCL : 0 < CL) (hE : 0 ≤ E)
    (hk : divergence (P.map (fun ω => (X ω,U ω))) CL ≤ ENNReal.ofReal (E/2)) :
    Nonempty (Joined P X U v CL E) := by
  rw [divergence, Measure.fst_map_prodMk hX hU] at hk
  obtain ⟨L,hL,hjoint,hint,hcost⟩ :=
    NoisyConditional.partner P hX hU hCL (div_nonneg hE zero_le_two) hk
  let μ := P ⊗ₘ L
  let Y : Ω × Space m → Space n × W := fun z => X z.1
  have hY : Measurable Y := hX.comp measurable_fst
  have hf : MeasurePreserving Prod.fst μ P := ⟨measurable_fst, Measure.fst_compProd P L⟩
  have he : μ.map Y = P.map X := by
    change μ.map (X ∘ Prod.fst) = _
    rw [← Measure.map_map hX measurable_fst, hf.map_eq]
  have hl : MeasurePreserving (fun z => (Y z,z.2)) μ ((μ.map Y).prod (normal m CL)) :=
    ⟨hY.prodMk measurable_snd,by rw [he]; exact hjoint⟩
  have hiy : Integrable (fun z => ‖(Y z).1‖^2) μ := hf.integrable_comp_of_integrable hi
  obtain ⟨K,hK,hp,hπ,hprod⟩ := gaussian_extension_product hY hiy v hl
  have hm : Measurable (fun z : Ω × Space m => ‖U z.1-z.2‖^2) := by fun_prop
  rw [he] at hπ hprod hl
  refine ⟨μ ⊗ₘ K.comap Y hY,inferInstance,⟨L,K,hY,hL,hK,rfl⟩,hf.comp hp,hl.comp hp,hprod,hπ,
    hp.integrable_comp_of_integrable hint,?_⟩
  exact (hp.hasLaw.integral_comp (f := fun z : Ω × Space m => ‖U z.1-z.2‖^2) hm.aestronglyMeasurable).trans_le
    (hcost.trans_eq (by ring))

omit [TopologicalSpace W] [PolishSpace W] [BorelSpace W] [IsProbabilityMeasure P] in
theorem Joined.scaled {g : ℝ} (j : Joined P X U v CL E) (hg : 0 ≤ g) :
    g * (∫ z, ‖U z.1.1 - z.1.2‖^2 ∂j.law) ≤ g*CL*E := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left j.low_cost hg

omit [TopologicalSpace W] [PolishSpace W] [BorelSpace W] [IsProbabilityMeasure P] in
/-- The expected squared displacement of the two blocks together.
The first term is the exact minimum over all admissible plans. -/
theorem Joined.total (j : Joined P X U v CL E) (hX : Measurable X) :
    (∫ z, ‖(X z.1.1).1 - z.2‖^2 + ‖U z.1.1 - z.1.2‖^2 ∂j.law) =
      cost (j.law.map (projection X)) + ∫ z, ‖U z.1.1 - z.1.2‖^2 ∂j.law := by
  have hp : Measurable (projection (m := m) X) := (hX.comp measurable_fst.fst).prodMk measurable_snd
  have hf : Measurable (fun z : (Space n × W) × Space n => ‖z.1.1 - z.2‖^2) := by fun_prop
  have hi : Integrable (fun z => ‖(X z.1.1).1 - z.2‖^2) j.law :=
    (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp j.plan.finite
  rw [integral_add hi j.low_integrable, cost, integral_map hp.aemeasurable hf.aestronglyMeasurable]
  rfl

omit [TopologicalSpace W] [PolishSpace W] [BorelSpace W] [IsProbabilityMeasure P] in
/-- An upper bound on the optimal first cost, for example the one
from the weak coordinate comparison, applies on the same extension. -/
theorem Joined.scaled_total (j : Joined P X U v CL E) (hX : Measurable X)
    {g J : ℝ} (hg : 0 ≤ g) {π : Measure ((Space n × W) × Space n)}
    (hπ : Optimal (P.map X) (normal n v) π) (hc : cost π ≤ J) :
    g * (∫ z, ‖(X z.1.1).1 - z.2‖^2 + ‖U z.1.1 - z.1.2‖^2 ∂j.law) ≤
      g*J + g*CL*E := by
  rw [j.total hX, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((j.plan.minimal π hπ.prob hπ.toPlan).trans hc) hg) (j.scaled hg)

private theorem combine {T d a b c g Q θ M R : ℝ}
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hQ : 0 ≤ Q) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ c*Q) :
    T + d + b*R + a*g*(Q+θ*M) ≤ T + (a+b+c)*(R+Q+g*θ*M) := by
  have hm : 0 ≤ g*θ*M := by positivity
  have h₁ : g*(Q+θ*M) ≤ R+Q+g*θ*M := by
    linarith only [hR, mul_le_of_le_one_left hQ hg1]
  have h₂ : R ≤ R+Q+g*θ*M := by linarith only [hQ,hm]
  have h₃ : Q ≤ R+Q+g*θ*M := by linarith only [hR,hm]
  linarith only [hd, mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_left h₃ hc]

/-- Comparison on the common low coordinates. The laws σ and τ use the
same side observation at the two heats. The law υ uses the pilot and
the conditional mean at the upper heat. The two information changes
and the entropy drop are compared before either Gaussian is sampled. -/
theorem low [Nonempty W] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace C] [Nonempty C] (hX : Measurable X) (hU : Measurable U)
    (hi : Integrable (fun ω => ‖(X ω).1‖^2) P) (v : ℝ) (hCL : 0 < CL)
    {σ τ : Measure (B × Space m)} {υ : Measure (C × Space m)}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] [IsProbabilityMeasure υ]
    {T D t R g θ M Q x d a b w : ℝ}
    (h₁ : P.map U = σ.snd) (h₂ : τ.snd = υ.snd)
    (hchange : info (P.map (fun ω => (X ω,U ω))) ≤ info σ + ENNReal.ofReal (a*g*(Q+θ*M)/2))
    (hhot : info τ ≤ info υ + ENNReal.ofReal ((1+x)*d/2))
    (hdrop : divergence σ CL ≤ divergence τ w + ENNReal.ofReal ((D-1)/(1-t)*R/2))
    (hT : divergence υ w ≤ ENNReal.ofReal (T/2))
    (hD : 1 ≤ D) (ht : t < 1) (hR : 0 ≤ R) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hx : 0 ≤ x)
    (hd : 0 ≤ d) (hd' : d ≤ b*Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hT0 : 0 ≤ T) :
    Nonempty (Joined P X U v CL (T + (a+(D-1)/(1-t)+(1+x)*b)*(R+Q+g*θ*M))) := by
  let : IsProbabilityMeasure (P.map (fun ω => (X ω,U ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hU).aemeasurable).mpr inferInstance
  have hr : 0 ≤ (D-1)/(1-t) := div_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr ht.le)
  have he : (P.map (fun ω => (X ω,U ω))).snd = σ.snd :=
    (Measure.snd_map_prodMk hX hU).trans h₁
  refine join hX hU hi v hCL (by positivity) ?_
  have hd₁ : (1+x)*d ≤ (1+x)*b*Q := by
    rw [mul_assoc (1+x)]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hh := compare he h₂ hchange hhot hdrop hT (by positivity)
    (by positivity) (by positivity) hT0
  exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (combine hg hg1 hQ hθ hM hR ha hr (by positivity) hd₁) zero_le_two))

end Six.CostLow
