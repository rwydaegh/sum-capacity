import Six.RealFlowCoupling
import Six.EntranceRealDistance

/-! Lift a conditional transport plan to the full observation. The cost
is preserved by the coordinate injection. Orthogonality to the moving
signal uses the original residual moment and the independence of the
fresh noise, so it need not hold separately at each disclosed label. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Comparison Comparison.TwoRows Real Letters.Channel
open scoped RealInnerProductSpace ProbabilityTheory

variable {ι J A κ Ω Ω' Ξ E : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : Classes ι J (Space n) A} {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ E)
    {ν : Measure Ξ} {D : Ξ → E}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {p : Ξ → Ω × E} {q : Ξ → Ω' × E}

local notation "γ" => stdGaussian E

omit [MeasurableSingletonClass ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem plan_cost (c : Classes.Plan a k v b u)
    (hi : ∀ l, Integrable (fun z => a.blockDistance l z.2) (a.μ ⊗ₘ c.K))
    (axis : J ↪ κ) (active : ∀ l, univ.filter (fun j => row j = some l) =
      (univ.filter (fun j => a.row j = l)).map axis)
    {L : Ξ → A × (Space n × Space n)} (hL : HasLaw L (a.μ ⊗ₘ c.K) ν)
    (hd : MemLp D 2 ν)
    (he : ∀ j, ∀ᵐ w ∂ν, ⟪e (axis j),D w⟫ = ⟪a.e j,(L w).2.1-(L w).2.2⟫)
    (l : Bool) :
    (∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, ⟪e j,D w⟫^2 ∂ν) =
      c.average a k v b l := by
  rw [active l,sum_map,← integral_finsetSum _ (fun j _ =>
    (show Integrable (fun w => ⟪e (axis j),D w⟫^2) ν from
      ((displacement e hd).lp (axis j)).integrable_sq))]
  refine Eq.trans ?_ (hL.integral_comp (hi l).aestronglyMeasurable)
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr he] with w hw
  simp only [Function.comp_apply,Classes.blockDistance,hw]

private theorem residual_centered {Q : Ω' → E} (hQ : MemLp Q 2 ρ)
    (T : κ → ℝ) (j : κ) :
    (∫ w, ⟪e j,Q w.1⟫ * (gaussianResidual e ρ T).val j w ∂ρ.prod γ) = 0 := by
  have hi : MemLp (fun w : Ω' × E => ⟪e j,Q w.1⟫) 2 (ρ.prod γ) :=
    (hQ.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e j))
  have hh : Integrable (fun w => ⟪e j,Q w.1⟫ * (gaussianResidual e ρ T).val j w) (ρ.prod γ) :=
    hi.integrable_mul ((gaussianResidual e ρ T).lp j)
  rw [integral_prod _ hh]
  simp only [gaussianResidual,integral_const_mul,HeatBlocks.noise_mean,mul_zero,integral_zero]

set_option maxHeartbeats 850000 in
omit [IsProbabilityMeasure μ] in
private theorem center_transfer (hp : HasLaw p (μ.prod γ) ν) (hq : HasLaw q (ρ.prod γ) ν)
    {Q : Ω → E} {Q' : Ω' → E} (hQ : MemLp Q 2 μ) (hQ' : MemLp Q' 2 ρ)
    (T : κ → ℝ) (Z : Family κ (μ.prod γ)) (j : κ)
    (hs : ∀ᵐ w ∂ν, ⟪e j,Q (p w).1⟫ = ⟪e j,Q' (q w).1⟫)
    (hz : ∀ᵐ w ∂ν, Z.val j (p w) = √(T j) * ⟪e j,(q w).2⟫ + ⟪e j,D w⟫) :
    (∫ w, ⟪e j,Q' (q w).1⟫ * ⟪e j,D w⟫ ∂ν) =
      ∫ w, ⟪e j,Q w.1⟫ * Z.val j w ∂μ.prod γ := by
  let f (z : Ω × E) := ⟪e j,Q z.1⟫ * Z.val j z
  let g (z : Ω' × E) := ⟪e j,Q' z.1⟫ * (gaussianResidual e ρ T).val j z
  have hf : Integrable f (μ.prod γ) :=
    ((hQ.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e j))).integrable_mul (Z.lp j)
  have hg : Integrable g (ρ.prod γ) :=
    ((hQ'.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e j))).integrable_mul
      ((gaussianResidual e ρ T).lp j)
  calc
    _ = ∫ w, (f ∘ p) w - (g ∘ q) w ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hs,hz] with w hw hw'
      simp only [Function.comp_apply,f,g,gaussianResidual,hw,hw',mul_add,add_sub_cancel_left]
    _ = _ := by
      rw [integral_sub (hp.integrable_comp hf) (hq.integrable_comp hg),
        hp.integral_comp hf.aestronglyMeasurable,hq.integral_comp hg.aestronglyMeasurable]
      have h₀ : (∫ w, g w ∂ρ.prod γ) = 0 := residual_centered e hQ' T j
      rw [h₀,sub_zero]

set_option maxHeartbeats 1000000 in
def transport_of_plan (c : Classes.Plan a k v b u)
    (hi : ∀ l, Integrable (fun z => a.blockDistance l z.2) (a.μ ⊗ₘ c.K))
    (hcost : (∑ l, c.average a k v b l / target k v b u l) ≤ a.divergence k v b u)
    (axis : J ↪ κ) (active : ∀ l, univ.filter (fun j => row j = some l) =
      (univ.filter (fun j => a.row j = l)).map axis)
    {L : Ξ → A × (Space n × Space n)} (hL : HasLaw L (a.μ ⊗ₘ c.K) ν)
    (hd : MemLp D 2 ν)
    (he : ∀ j, ∀ᵐ w ∂ν, ⟪e (axis j),D w⟫ = ⟪a.e j,(L w).2.1-(L w).2.2⟫)
    (hp : HasLaw p (μ.prod γ) ν) (hq : HasLaw q (ρ.prod γ) ν)
    {Q X : Ω → E} {Q' Y : Ω' → E} {S T : κ → ℝ}
    (hQ : MemLp Q 2 μ) (hQ' : MemLp Q' 2 ρ) (Z : Family κ (μ.prod γ))
    (hs : ∀ j l, row j = some l → ∀ᵐ w ∂ν, ⟪e j,Q (p w).1⟫ = ⟪e j,Q' (q w).1⟫)
    (hz : ∀ j l, row j = some l → ∀ᵐ w ∂ν,
      Z.val j (p w) = √(T j) * ⟪e j,(q w).2⟫ + ⟪e j,D w⟫)
    (hobs : ∀ᵐ w ∂ν, output e S X (p w) = output e T Y (q w) + D w)
    (hkeep : ∀ j, row j = none → ∀ᵐ w ∂ν, ⟪e j,D w⟫ = 0)
    (hc : ∀ l, (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, ⟪e j,Q w.1⟫ * Z.val j w ∂μ.prod γ) = 0)
    {M : Bool → ℝ} (hm : ∀ l, (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, Z.val j w ^ 2 ∂μ.prod γ) = M l) :
    Transport row e p q ν X Y Q' S T (target k v b u) M (a.divergence k v b u) where
  D := D
  observed := hobs
  kept := hkeep
  centered l := by
    refine Eq.trans ?_ (hc l)
    exact sum_congr rfl fun j hj => center_transfer e hp hq hQ hQ' T Z j (hs j l (mem_filter.mp hj).2)
      (hz j l (mem_filter.mp hj).2)
  second l := by
    refine Eq.trans ?_ (hm l)
    refine sum_congr rfl fun j hj => ?_
    refine Eq.trans ?_ (hp.integral_comp (Z.lp j).integrable_sq.aestronglyMeasurable)
    refine integral_congr_ae ?_
    filter_upwards [hz j l (mem_filter.mp hj).2] with w hw
    simp only [Function.comp_apply,hw]
  bound := by
    simp_rw [plan_cost row e c hi axis active hL hd he]
    exact hcost

end Six.EntranceReal.RealFlow
