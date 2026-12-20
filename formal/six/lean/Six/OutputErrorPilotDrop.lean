import Six.OutputErrorFisher
import Six.OutputErrorExchange
import Six.OutputErrorSchedule

/-! # The clean pilot score from the two observed losses

Exchange the private pilot and the noisy class mean in the drop of
relative loss. The entire increase is charged to the information of
the mean reading after the unit pilot.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real Set Comparison FineInformation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace B] {n : ℕ} (e : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → B} {X : Ω → E}
    {Y : Ω → Space n} {p a b : ℝ}

local notation "γ" => stdGaussian (Space n)
local notation "η" => stdGaussian E

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem entropy_floor (hl : Measurable L) (hy : Measurable Y) (hj : MemLp Y 2 μ) :
    entropy (Measure.dirac (0 : Space n)) id ≤ entropyGiven μ L Y := by
  have he := entropyGiven_translate (μ := μ) measurable_id
    (measurable_const (a := (0 : Space n))) hy
  simp only [id_eq,zero_add] at he
  rw [← entropyGiven_zero μ measurable_id,← he]
  exact entropyGiven_refinement measurable_id hy hj.norm.integrable_sq hl

def gain (L : Ω → B) (X : Ω → E) (Y : Ω → Space n) (t : ℝ) :=
  2 * (entropyGiven (μ.prod η) (paired (fun z => inverseDev t • X z) L) (Y ∘ Prod.fst) -
    entropy (Measure.dirac (0 : Space n)) id)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem loss_exchange (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ) (p t : ℝ) :
    loss (μ.prod γ) (paired Y L) (X ∘ Prod.fst) p t - loss μ L X p t =
      2 * (entropyGiven μ L Y - entropy (Measure.dirac (0 : Space n)) id) -
        gain μ L X Y t := by
  have hh := exchange (μ := μ) (X := fun z => inverseDev t • X z) hl
    (hx.const_smul (inverseDev t)) hy (hi.const_smul (inverseDev t)) hj
  unfold loss gain
  simp only [Function.comp_apply,integral_fun_fst (fun z => ‖X z‖^2),probReal_univ,one_smul]
  simp only [Function.comp_def] at hh ⊢
  linarith only [hh]

include e in
theorem final_score (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ) (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*score (μ.prod γ) (paired Y L) (X ∘ Prod.fst) p b ≤
      loss μ L X p a-loss μ L X p b + gain μ L X Y b := by
  have hu : Measurable (paired Y L) :=
    ((hy.comp measurable_fst).add measurable_snd).prodMk (hl.comp measurable_fst)
  have he := (interval_drop e hu (hx.comp measurable_fst) (hi.comp_fst γ) hp ha hab).1
  have h₀ : Measurable (paired (fun z => inverseDev a • X z) L) :=
    (((hx.comp measurable_fst).const_smul (inverseDev a)).add measurable_snd).prodMk
      (hl.comp measurable_fst)
  have h₁ : 0 ≤ gain μ L X Y a := mul_nonneg zero_le_two (sub_nonneg.mpr
    (entropy_floor (μ.prod η) h₀ (hy.comp measurable_fst) (hj.comp_fst η)))
  linarith only [he,h₁,loss_exchange μ hl hx hy hi hj p a,loss_exchange μ hl hx hy hi hj p b]

open PilotCharge

include e in
theorem score_bound {m : ℕ} (x : Word m) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (hl : Measurable L) (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ) (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b)
    {ξ τ : ℝ} (hg : 0 < v.g) (hθ : 0 < k.θ)
    (hτ : τ < 1) (hξ : 0 < ξ) (hξ' : ξ < 1) (hx' : v.g*v.r ≤ 1)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂PilotCharge.law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (he : b-a = 1-τ)
    (hdrop : loss μ L X p a-loss μ L X p b ≤ i.R)
    (hgain : gain μ L X Y b ≤ addedCost x k F s h (1+ξ/4)) :
    score (μ.prod γ) (paired Y L) (X ∘ Prod.fst) p b ≤ scoreRate τ ξ k.res * M v i j := by
  have hm := (final_score e μ hl hx hy hi hj hp ha hab).trans (add_le_add hdrop hgain)
  rw [he] at hm
  have hc := side_total x k F s h hθ hξ hξ' hx' (by positivity : 0 < 1+ξ/4) hJ hD
  have h₁ := (M_bounds (i := i) (j := j) hg).2.1
  have h₂ : i.J ≤ M v i j := by
    unfold M
    linarith only [residual_nonneg v i j hg,i.hR]
  have h₃ : Comparison.residual v i j ≤ M v i j := by
    unfold M
    linarith only [i.hJ,i.hR]
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂
    (hres.trans (mul_le_mul_of_nonneg_left h₃ k.res_nonneg))) (predictK_pos hξ).le
  have ha' := integral_nonneg (μ := terminalLaw x k F s h (1-k.θ)) (fun y =>
    show 0 ≤ (sideInfo x k F s h (1+ξ/4) y).toReal from ENNReal.toReal_nonneg)
  unfold addedCost at hm
  rw [integral_const_mul] at hc hm
  rw [scoreRate,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hτ)]
  linarith only [hm,hc,h₁,h₄,mul_nonneg hξ.le ha']

end Six.OutputError.Gaussian
