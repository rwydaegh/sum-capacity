import Six.LowTransport
import Six.NoisyConditional

/-! # Restoring independence after a change of side observation

An initial Gaussian partner is independent of the old side observation.
After heating the new observation, the cost of restoring independence
is controlled by the original squared displacement of the observation.
The remaining estimate uses the three legs of the resulting coupling.
-/

noncomputable section
namespace Six.WeakTransport
open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open GaussianInputs LowTransport
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m n : ℕ} {Z X N : Ω → Space n} {W T : Ω → Space m} {q b ζ J D : ℝ}

/-- The new observation includes an independent noise increment of variance b. -/
def heated (W : Ω → Space m) (z : Ω × Space m) := W z.1 + z.2

theorem heated_measurable (hW : Measurable W) : Measurable (heated W) :=
  (hW.comp measurable_fst).add measurable_snd

/-- Shift the observation and transport back to the product reference.
The two in the Gaussian shift denominator cancels the Talagrand factor. -/
theorem restore (hW : Measurable W) (hT : Measurable T) (hN : Measurable N)
    (hq : 0 < q) (hb : 0 < b)
    (hjoint : P.map (fun ω => (T ω, N ω)) = (P.map T).prod (normal n q))
    (hi : Integrable (fun ω => ‖W ω - T ω‖^2) P) :
    let μ := P.prod (normal m b)
    ∃ κ : Kernel (Ω × Space m) (Space n), IsMarkovKernel κ ∧
      (μ ⊗ₘ κ).map (fun z => (heated W z.1, z.2)) = (μ.map (heated W)).prod (normal n q) ∧
      Integrable (fun z => ‖N z.1.1 - z.2‖^2) (μ ⊗ₘ κ) ∧
      (∫ z, ‖N z.1.1 - z.2‖^2 ∂μ ⊗ₘ κ) ≤ q/b * ∫ ω, ‖W ω - T ω‖^2 ∂P := by
  intro μ
  have hn := congrArg Measure.snd hjoint
  rw [Measure.snd_map_prodMk hT hN, Measure.snd_prod] at hn
  have hk := HeatShift.information P hT hW hN hb hi
  dsimp only at hk
  rw [HeatShift.observation_snd P hW hN, hn, hjoint, klDiv_self, zero_add] at hk
  unfold HeatShift.observation at hk
  rw [Measure.fst_map_prodMk (by fun_prop) (by fun_prop)] at hk
  have h0 : 0 ≤ ∫ ω, ‖W ω - T ω‖^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨κ, hκ, hpair, hint, hcost⟩ :=
    NoisyConditional.partner μ (heated_measurable hW) (hN.comp measurable_fst)
      hq (div_nonneg h0 (by positivity)) hk
  refine ⟨κ, hκ, hpair, hint, hcost.trans_eq ?_⟩
  ring

private theorem weighted_square (hζ : 0 < ζ) (a c d : ℝ) :
    (c + (a + d))^2 ≤ (1+ζ)*c^2 + 2*(1+ζ⁻¹)*(a^2+d^2) := by
  have h : (c+(a+d))^2 ≤ (1+ζ)*c^2+(1+ζ⁻¹)*(a+d)^2 := by
    apply (mul_le_mul_iff_right₀ hζ).mp
    field_simp
    nlinarith [sq_nonneg (ζ*c-(a+d))]
  have hs : (a+d)^2 ≤ 2*(a^2+d^2) := by nlinarith [sq_nonneg (a-d)]
  exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 1+ζ⁻¹)).trans_eq (by ring)))

theorem three_legs (hζ : 0 < ζ) (z x y r : Space n) :
    ‖z-r‖^2 ≤ (1+ζ)*‖x-y‖^2 + 2*(1+ζ⁻¹)*(‖z-x‖^2 + ‖y-r‖^2) := by
  have hn : ‖z-r‖ ≤ ‖x-y‖ + (‖z-x‖ + ‖y-r‖) := by
    calc
      _ = ‖(x-y) + ((z-x) + (y-r))‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (weighted_square hζ _ _ _)

omit [IsProbabilityMeasure P] in
/-- Integrate the three displacements on an extension, charging the
first two on the original probability space. -/
theorem integrated {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {f : Ξ → Ω} {R : Ξ → Space n} (hf : MeasurePreserving f μ P) (hζ : 0 < ζ)
    (hZX : Integrable (fun ω => ‖Z ω-X ω‖^2) P)
    (hXN : Integrable (fun ω => ‖X ω-N ω‖^2) P)
    (hNR : Integrable (fun ξ => ‖N (f ξ)-R ξ‖^2) μ) :
    (∫ ξ, ‖Z (f ξ) - R ξ‖^2 ∂μ) ≤
      (1+ζ)*(∫ ω, ‖X ω-N ω‖^2 ∂P) +
      2*(1+ζ⁻¹)*((∫ ω, ‖Z ω-X ω‖^2 ∂P) + ∫ ξ, ‖N (f ξ)-R ξ‖^2 ∂μ) := by
  have ha := hf.integrable_comp_of_integrable hZX
  have hc := hf.integrable_comp_of_integrable hXN
  have hc' := hc.const_mul (1+ζ)
  have he := (ha.fun_add hNR).const_mul (2*(1+ζ⁻¹))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hc'.fun_add he)
    (ae_of_all _ fun ξ => three_legs hζ (Z (f ξ)) (X (f ξ)) (N (f ξ)) (R ξ))).trans_eq ?_
  rw [integral_add hc' he, integral_const_mul, integral_const_mul,
    integral_add ha hNR, hf.hasLaw.integral_comp hXN.aestronglyMeasurable,
    hf.hasLaw.integral_comp hZX.aestronglyMeasurable]

/-- Every kernel with the required product marginal furnishes a competitor
for the minimum. -/
theorem compare (hZ : Measurable Z) (hW : Measurable W)
    (κ : Kernel Ω (Space n)) [IsMarkovKernel κ]
    (hj : (P ⊗ₘ κ).map (fun z => (W z.1, z.2)) = (P.map W).prod (normal n q))
    {π : Measure ((Space n × Space m) × Space n)}
    (hπ : Optimal (P.map (fun ω => (Z ω,W ω))) (normal n q) π) :
    cost π ≤ ∫ z, ‖Z z.1-z.2‖^2 ∂P ⊗ₘ κ := by
  let F (z : Ω × Space n) := ((Z z.1, W z.1), z.2)
  have hf : Measurable F := ((hZ.prodMk hW).comp measurable_fst).prodMk measurable_snd
  have hp : Plan (P.map (fun ω => (Z ω,W ω))) (normal n q) ((P ⊗ₘ κ).map F) := by
    constructor
    · change ((P ⊗ₘ κ).map F).map Prod.fst = _
      rw [Measure.map_map measurable_fst hf]
      change (P ⊗ₘ κ).map ((fun ω => (Z ω, W ω)) ∘ Prod.fst) = _
      rw [← Measure.map_map (hZ.prodMk hW) measurable_fst, ← Measure.fst, Measure.fst_compProd]
    · rw [Measure.snd_map_prodMk hZ hW, Measure.map_map (measurable_snd.prodMap measurable_id) hf]
      exact hj
  refine (hπ.minimal _ inferInstance hp).trans_eq ?_
  unfold cost
  rw [integral_map hf.aemeasurable (by fun_prop)]

/-- Joint law that is fixed when minimizing the low-coordinate cost. -/
def observation (P : Measure Ω) (Z : Ω → Space n) (W : Ω → Space m) (b : ℝ) :=
  (P.prod (normal m b)).map (fun z => (Z z.1, heated W z))

/-- The weak transport estimate. Here J bounds the original Gaussian
coupling and D bounds the combined squared change of the two observations. -/
theorem bound (hZ : Measurable Z) (hW : Measurable W) (hT : Measurable T) (hN : Measurable N)
    (hq : 0 < q) (hb : 0 < b) (hζ : 0 < ζ)
    (hjoint : P.map (fun ω => (T ω, N ω)) = (P.map T).prod (normal n q))
    (hZX : Integrable (fun ω => ‖Z ω-X ω‖^2) P)
    (hXN : Integrable (fun ω => ‖X ω-N ω‖^2) P)
    (hWT : Integrable (fun ω => ‖W ω-T ω‖^2) P)
    (hJ : (∫ ω, ‖X ω-N ω‖^2 ∂P) ≤ J)
    (hD : (∫ ω, ‖Z ω-X ω‖^2 ∂P) + (∫ ω, ‖W ω-T ω‖^2 ∂P) ≤ D)
    {π : Measure ((Space n × Space m) × Space n)}
    (hπ : Optimal (observation P Z W b) (normal n q) π) :
    cost π ≤ (1+ζ)*J + 2*(1+ζ⁻¹)*(1+q/b)*D := by
  let μ := P.prod (normal m b)
  obtain ⟨κ, hκ, hpair, hint, hcost⟩ := restore hW hT hN hq hb hjoint hWT
  have h₁ : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have h₂ : MeasurePreserving Prod.fst μ P := ⟨measurable_fst, Measure.fst_prod⟩
  have hc := compare (hZ.comp measurable_fst) (heated_measurable hW) κ hpair hπ
  have hu := integrated (R := Prod.snd) (h₂.comp h₁) hζ hZX hXN hint
  refine hc.trans (hu.trans (add_le_add (mul_le_mul_of_nonneg_left hJ (by positivity)) ?_))
  rw [mul_assoc (2*(1+ζ⁻¹))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : 0 ≤ ∫ ω, ‖Z ω-X ω‖^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ ∫ ω, ‖W ω-T ω‖^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  refine (add_le_add le_rfl hcost).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The two finite displacement costs and the Gaussian marginal alone
ensure that the destination observation has finite second moment. -/
theorem finite_second (hZ : Measurable Z) (hX : Measurable X)
    (hT : Measurable T) (hN : Measurable N)
    (hjoint : P.map (fun ω => (T ω, N ω)) = (P.map T).prod (normal n q))
    (hZX : Integrable (fun ω => ‖Z ω-X ω‖^2) P)
    (hXN : Integrable (fun ω => ‖X ω-N ω‖^2) P) :
    Integrable (fun ω => ‖Z ω‖^2) P := by
  have hn := congrArg Measure.snd hjoint
  rw [Measure.snd_map_prodMk hT hN, Measure.snd_prod] at hn
  have hp : MeasurePreserving N P (normal n q) := ⟨hN, hn⟩
  have h₁ : MemLp (fun ω => Z ω-X ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hZ.sub hX).aestronglyMeasurable).mpr hZX
  have h₂ : MemLp (fun ω => X ω-N ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hX.sub hN).aestronglyMeasurable).mpr hXN
  have h₃ : MemLp N 2 P :=
    (memLp_two_iff_integrable_sq_norm hN.aestronglyMeasurable).mpr
      (hp.integrable_comp_of_integrable (normal_energy n q))
  apply (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp
  have he : (fun ω => Z ω-X ω) + ((fun ω => X ω-N ω) + N) = Z := by
    funext ω
    simp only [Pi.add_apply, sub_add_cancel]
  exact he ▸ h₁.add (h₂.add h₃)

/-- Existence and upper bound in one statement, without an a priori
moment assumption on Z or a previously chosen minimizing plan. -/
theorem exists_bound (hZ : Measurable Z) (hX : Measurable X)
    (hW : Measurable W) (hT : Measurable T) (hN : Measurable N)
    (hq : 0 < q) (hb : 0 < b) (hζ : 0 < ζ)
    (hjoint : P.map (fun ω => (T ω, N ω)) = (P.map T).prod (normal n q))
    (hZX : Integrable (fun ω => ‖Z ω-X ω‖^2) P)
    (hXN : Integrable (fun ω => ‖X ω-N ω‖^2) P)
    (hWT : Integrable (fun ω => ‖W ω-T ω‖^2) P)
    (hJ : (∫ ω, ‖X ω-N ω‖^2 ∂P) ≤ J)
    (hD : (∫ ω, ‖Z ω-X ω‖^2 ∂P) + (∫ ω, ‖W ω-T ω‖^2 ∂P) ≤ D) :
    ∃ π, Optimal (observation P Z W b) (normal n q) π ∧
      cost π ≤ (1+ζ)*J + 2*(1+ζ⁻¹)*(1+q/b)*D := by
  have h₁ : MeasurePreserving Prod.fst (P.prod (normal m b)) P :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have h₂ := (hZ.comp measurable_fst).prodMk (heated_measurable hW)
  have hi : Integrable (fun z : Space n × Space m => ‖z.1‖^2) (observation P Z W b) :=
    (integrable_map_measure (by fun_prop) h₂.aemeasurable).mpr
      (h₁.integrable_comp_of_integrable (finite_second hZ hX hT hN hjoint hZX hXN))
  have : IsProbabilityMeasure (observation P Z W b) := by unfold observation; infer_instance
  obtain ⟨π, hπ⟩ := LowTransport.gaussian _ hi q
  exact ⟨π, hπ, bound hZ hW hT hN hq hb hζ hjoint hZX hXN hWT hJ hD hπ⟩

set_option maxHeartbeats 550000 in
/-- The two couplings need only agree on the joint law of `(X,T)`.
Disintegrate the first one over this pair and append its Gaussian
coordinate to the second experiment. -/
theorem glue (hZ : Measurable Z) (hX : Measurable X)
    (hW : Measurable W) (hT : Measurable T)
    (hq : 0 < q) (hb : 0 < b) (hζ : 0 < ζ)
    {γ : Measure ((Space n × Space m) × Space n)} [IsProbabilityMeasure γ]
    (hγ : Plan (P.map (fun ω => (X ω,T ω))) (normal n q) γ)
    (hi : Integrable (fun z => ‖z.1.1-z.2‖^2) γ) (hJ : cost γ ≤ J)
    (hZX : Integrable (fun ω => ‖Z ω-X ω‖^2) P)
    (hWT : Integrable (fun ω => ‖W ω-T ω‖^2) P)
    (hD : (∫ ω, ‖Z ω-X ω‖^2 ∂P) + (∫ ω, ‖W ω-T ω‖^2 ∂P) ≤ D) :
    ∃ π, Optimal (observation P Z W b) (normal n q) π ∧
      cost π ≤ (1+ζ)*J + 2*(1+ζ⁻¹)*(1+q/b)*D := by
  let L (ω : Ω) := (X ω, T ω)
  have hl : Measurable L := hX.prodMk hT
  let μ := P ⊗ₘ γ.condKernel.comap L hl
  have hp : MeasurePreserving Prod.fst μ P := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hg : MeasurePreserving (Prod.map L id) μ γ := lift_plan hl γ hγ.obs
  have hj : μ.map (fun z => (T z.1, z.2)) =
      (μ.map (T ∘ Prod.fst)).prod (normal n q) := by
    rw [← Measure.map_map hT measurable_fst, hp.map_eq]
    have he := hγ.independent
    rw [Measure.snd_map_prodMk hX hT, ← hg.map_eq,
      Measure.map_map (measurable_snd.prodMap measurable_id) hg.measurable] at he
    exact he
  have h₁ : (∫ z, ‖X z.1 - z.2‖^2 ∂μ) ≤ J :=
    (hg.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le hJ
  have h₂ : (∫ z, ‖Z z.1-X z.1‖^2 ∂μ) + (∫ z, ‖W z.1-T z.1‖^2 ∂μ) ≤ D :=
    (congrArg₂ (· + ·) (hp.hasLaw.integral_comp hZX.aestronglyMeasurable)
      (hp.hasLaw.integral_comp hWT.aestronglyMeasurable)).trans_le hD
  have hobs : observation μ (Z ∘ Prod.fst) (W ∘ Prod.fst) b = observation P Z W b := by
    have hm := hp.prod (MeasurePreserving.id (normal m b))
    have ht : Measurable (fun z : Ω × Space m => (Z z.1, heated W z)) :=
      (hZ.comp measurable_fst).prodMk (heated_measurable hW)
    unfold observation
    rw [← hm.map_eq]
    exact (Measure.map_map ht hm.measurable).symm
  rw [← hobs]
  exact exists_bound (P := μ) (Z := Z ∘ Prod.fst) (X := X ∘ Prod.fst)
    (N := Prod.snd) (W := W ∘ Prod.fst) (T := T ∘ Prod.fst)
    (hZ.comp measurable_fst) (hX.comp measurable_fst)
    (hW.comp measurable_fst) (hT.comp measurable_fst) measurable_snd hq hb hζ hj
    (hp.integrable_comp_of_integrable hZX) (hg.integrable_comp_of_integrable hi)
    (hp.integrable_comp_of_integrable hWT) h₁ h₂

end Six.WeakTransport
