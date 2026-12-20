import Six.DirectSimRaise

/-! The second use of the high-coordinate trial. Add the same half
heat to both high components. The weak observation and the cost of the
coupling are unchanged. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel
  Comparison Frames TerminalRows HeatBlocks WeakTransport
open scoped Classical

section Coupling

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Space m} {K : ℝ}

theorem heated_cost (s : ℝ)
    (hi : Integrable (fun ω => ‖Y ω-X ω‖^2) μ)
    (hc : (∫ ω, ‖Y ω-X ω‖^2 ∂μ) ≤ K) :
    Integrable (fun z => ‖heated X z-heated Y z‖^2) (μ.prod (normal m s)) ∧
      (∫ z, ‖heated X z-heated Y z‖^2 ∂μ.prod (normal m s)) ≤ K := by
  have hp : MeasurePreserving Prod.fst (μ.prod (normal m s)) μ :=
    ⟨measurable_fst, Measure.fst_prod⟩
  simp only [heated,add_sub_add_right_eq_sub,norm_sub_rev (X _)]
  exact ⟨hp.integrable_comp_of_integrable hi,
    (hp.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le hc⟩

end Coupling

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Space (Fintype.card (weak d w j))}
    {X Y : Ω → Space (Fintype.card (parts d w (!j)))}
    {U : Ω → Space (Fintype.card (lowSet x d w j v))}
    {σ : Measure (Space (Fintype.card (weak d w j)) × Space (Fintype.card (parts d w (!j))))}
    {a c K : ℝ}

local notation "m" => Fintype.card (parts d w (!j))
local notation "t" => (b.d/2)
local notation "ρ" => Measure.prod μ (normal m t)

theorem input_observation (hc : c^2*(v.g*v.r) ≤ t) (hz : Measurable Z) (hx : Measurable X)
    (hu : Measurable U) (hlaw : μ.map (fun ω => ((Z ω,X ω),U ω)) = target d w j x v k b a c t) :
    WeakTransport.observation μ Z X t = (target d w j x v k b a c b.d).fst := by
  have ht : 0 ≤ t := (half_pos (mul_pos (Real.exp_pos 1) b.η_pos)).le
  have hf := congrArg Measure.fst hlaw
  rw [Measure.fst_map_prodMk (hz.prodMk hx) hu] at hf
  have he := target_heat d w j x v k b ht ht hc hz hx hf
  rw [add_halves] at he
  exact he

theorem own_change (hc : c^2*(v.g*v.r) ≤ t) (hz : Measurable Z) (hx : Measurable X)
    (hy : Measurable Y) (hu : Measurable U)
    (hlaw : μ.map (fun ω => ((Z ω,X ω),U ω)) = target d w j x v k b a c t)
    (hi : Integrable (fun ω => ‖Y ω-X ω‖^2) μ)
    (hcost : (∫ ω, ‖Y ω-X ω‖^2 ∂μ) ≤ K)
    (hY : WeakTransport.observation μ Z Y t = σ) :
    MeasurePreserving (fun z => (Z z.1,heated X z)) ρ (target d w j x v k b a c b.d).fst ∧
    MeasurePreserving (fun z => (Z z.1,heated Y z)) ρ σ ∧
    Integrable (fun z => ‖heated X z-heated Y z‖^2) ρ ∧
    (∫ z, ‖heated X z-heated Y z‖^2 ∂ρ) ≤ K := by
  have he := input_observation d w j x v k b hc hz hx hu hlaw
  exact ⟨⟨(hz.comp measurable_fst).prodMk (heated_measurable hx),he⟩,
    ⟨(hz.comp measurable_fst).prodMk (heated_measurable hy),hY⟩,heated_cost t hi hcost⟩

end Six.DirectSim
