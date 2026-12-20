import Six.CostLow
import Six.WeakTransport
import Six.LowDisintegrate

/-! Conditional transport for the low coordinates. The Gaussian kernel
uses only the side information and the coordinate being replaced, even
when the experiment contains additional random variables. -/

noncomputable section
namespace Six.LowPartner

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open GaussianInputs LowTransport
open scoped ENNReal ProbabilityTheory

variable {m n : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {q D : ℝ}

/-- Pass from the average conditional divergence in doubled units to
the joint law with its own first marginal, in ordinary nats. -/
theorem divergence_bound (μ : Measure (U × Space n)) [IsProbabilityMeasure μ]
    (h : 2 * (∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst μ y) (normal n q) ∂μ.fst) ≤
      ENNReal.ofReal D) :
    CostLow.divergence μ q ≤ ENNReal.ofReal (D/2) := by
  rw [CostLow.divergence, ← LowDisintegrate.conditionalKL_eq, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_ofNat, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact h

/-- The extension keeps every variable of the original experiment. The
new Gaussian has product law with the side observation. -/
theorem partner {x : Ω → U × Space n} (hx : Measurable x) (hq : 0 < q) (hD : 0 ≤ D)
    (h : 2 * (∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst (P.map x) y)
      (normal n q) ∂(P.map x).fst) ≤ ENNReal.ofReal D) :
    ∃ K : Kernel (U × Space n) (Space n), IsMarkovKernel K ∧
      MeasurePreserving Prod.fst (P ⊗ₘ K.comap x hx) P ∧
      MeasurePreserving (fun z : Ω × Space n => ((x z.1).1,z.2))
        (P ⊗ₘ K.comap x hx) ((P.map x).fst.prod (normal n q)) ∧
      Integrable (fun z => ‖(x z.1).2 - z.2‖^2) (P ⊗ₘ K.comap x hx) ∧
      (∫ z, ‖(x z.1).2 - z.2‖^2 ∂P ⊗ₘ K.comap x hx) ≤ q * D := by
  let μ := P.map x
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hk := divergence_bound μ h
  have hid : μ.map (fun z => (z.1,z.2)) = μ := Measure.map_id
  obtain ⟨K,hK,hjoint,hi,hcost⟩ := NoisyConditional.partner μ measurable_fst measurable_snd
    hq (div_nonneg hD zero_le_two) (by rw [hid]; exact hk)
  have hl := lift_kernel (P := P) hx K
  have hm : MeasurePreserving (fun z : (U × Space n) × Space n => (z.1.1,z.2))
      (μ ⊗ₘ K) (μ.fst.prod (normal n q)) := ⟨measurable_fst.fst.prodMk measurable_snd,hjoint⟩
  refine ⟨K,hK,⟨measurable_fst, Measure.fst_compProd _ _⟩,hm.comp hl,
    hl.integrable_comp_of_integrable hi,?_⟩
  exact (hl.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le
    (hcost.trans_eq (by ring))


/-- Present the same coupling in the coordinate order used by the
minimization problem, retaining the cost on that joint law. -/
theorem plan {T : Ω → U} {X : Ω → Space n} (hT : Measurable T) (hX : Measurable X)
    (hq : 0 < q) (hD : 0 ≤ D)
    (h : let μ := P.map (fun ω => (T ω,X ω))
         2 * (∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst μ y) (normal n q) ∂μ.fst) ≤
           ENNReal.ofReal D) :
    ∃ π, IsProbabilityMeasure π ∧ Plan (P.map (fun ω => (X ω,T ω))) (normal n q) π ∧
      Integrable (fun z => ‖z.1.1 - z.2‖^2) π ∧ cost π ≤ q*D := by
  let x := fun ω => (T ω,X ω)
  have hx : Measurable x := hT.prodMk hX
  obtain ⟨K,hK,ho,hj,hi,hc⟩ := partner (P := P) hx hq hD h
  let μ := P ⊗ₘ K.comap x hx
  let F (z : Ω × Space n) := ((X z.1,T z.1),z.2)
  have hF : Measurable F := ((hX.prodMk hT).comp measurable_fst).prodMk measurable_snd
  have hg : Measurable (fun z : (Space n × U) × Space n => ‖z.1.1 - z.2‖^2) := by fun_prop
  refine ⟨μ.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance,
    ⟨?_,?_⟩,(integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).mpr hi,?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hF]
    change μ.map ((fun ω => (X ω,T ω)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hX.prodMk hT) measurable_fst, ho.map_eq]
  · have he := hj.map_eq
    erw [Measure.fst_map_prodMk hT hX] at he
    rw [Measure.snd_map_prodMk hX hT, Measure.map_map (measurable_snd.prodMap measurable_id) hF]
    exact he
  · rw [cost, integral_map hF.aemeasurable hg.aestronglyMeasurable]
    exact hc

/-- Gaussian transport of the first observation followed by the
change of side information. The minimizing plan is produced here. -/
theorem weak {Z X : Ω → Space n} {W T : Ω → Space m} {b ζ E : ℝ}
    (hZ : Measurable Z) (hX : Measurable X) (hW : Measurable W) (hT : Measurable T)
    (hq : 0 < q) (hb : 0 < b) (hζ : 0 < ζ) (hD : 0 ≤ D)
    (h : let μ := P.map (fun ω => (T ω,X ω))
         2 * (∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst μ y) (normal n q) ∂μ.fst) ≤
           ENNReal.ofReal D)
    (hZX : Integrable (fun ω => ‖Z ω-X ω‖^2) P)
    (hWT : Integrable (fun ω => ‖W ω-T ω‖^2) P)
    (hE : (∫ ω, ‖Z ω-X ω‖^2 ∂P) + (∫ ω, ‖W ω-T ω‖^2 ∂P) ≤ E) :
    ∃ π, Optimal (WeakTransport.observation P Z W b) (normal n q) π ∧
      cost π ≤ (1+ζ)*(q*D) + 2*(1+ζ⁻¹)*(1+q/b)*E := by
  obtain ⟨π,hπ,hp,hi,hc⟩ := plan (P := P) hT hX hq hD h
  exact WeakTransport.glue hZ hX hW hT hq hb hζ hp hi hc hZX hWT hE

/-- If the side observation contains the other low block, both Gaussian
partners can be drawn on one extension. Their joint law with the high
observation factors into three marginals. -/
theorem join [TopologicalSpace U] [PolishSpace U] [BorelSpace U]
    {X : Ω → Space m × U} {Y : Ω → Space n} (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖(X ω).1‖^2) P) (v : ℝ) (hq : 0 < q) (hD : 0 ≤ D)
    (h : let μ := P.map (fun ω => (X ω,Y ω))
         2 * (∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst μ y) (normal n q) ∂μ.fst) ≤
           ENNReal.ofReal D) :
    Nonempty (CostLow.Joined P X Y v q D) := by
  have : IsProbabilityMeasure (P.map (fun ω => (X ω,Y ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY).aemeasurable).mpr inferInstance
  exact CostLow.join hX hY hi v hq hD (divergence_bound _ h)



/-- The measured conditional KL is often computed on a canonical law
for the split coordinates. A realization of that law on any experiment
has the same conditional transport budget. -/
theorem of_law {x : Ω → U × Space n} {μ : Measure (U × Space n)}
    [IsProbabilityMeasure μ] (hx : MeasurePreserving x P μ)
    (hq : 0 < q) (hf : LowDisintegrate.conditionalKL μ (normal n q) ≠ ∞)
    (h : 2 * (LowDisintegrate.conditionalKL μ (normal n q)).toReal ≤ D) :
    ∃ K : Kernel Ω (Space n), IsMarkovKernel K ∧
      MeasurePreserving Prod.fst (P ⊗ₘ K) P ∧
      MeasurePreserving (fun z : Ω × Space n => ((x z.1).1,z.2))
        (P ⊗ₘ K) (μ.fst.prod (normal n q)) ∧
      Integrable (fun z => ‖(x z.1).2 - z.2‖^2) (P ⊗ₘ K) ∧
      (∫ z, ‖(x z.1).2 - z.2‖^2 ∂P ⊗ₘ K) ≤ q * D := by
  have hμ := hx.map_eq
  subst μ
  have hD := (mul_nonneg zero_le_two ENNReal.toReal_nonneg).trans h
  have he : 2 * (∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst (P.map x) y)
      (normal n q) ∂(P.map x).fst) ≤ ENNReal.ofReal D := by
    have hk := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hf] at hk
    exact hk
  obtain ⟨K,hK,ho,hj,hi,hc⟩ := partner hx.measurable hq hD he
  exact ⟨K.comap x hx.measurable,inferInstance,ho,hj,hi,hc⟩

end Six.LowPartner
