import Six.OutputErrorFisher
import Six.OutputErrorExchange
import Six.OutputErrorRefinement
import Six.OutputErrorTrial

/-! # The short precision interval after a noisy side disclosure

Exchange the two Gaussian readings at both pilot heats. Subtraction
of the two widths cancels the undisturbed pilot entropy and both
reference terms. The later mean reading contributes a nonnegative
relative loss drop. Only the score for the first reading remains.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι α κ : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [Fintype κ] {n : ℕ}
    (e : OrthonormalBasis κ ℝ (Space n)) (b₀ : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → B} {T : Ω → α}
    {X : α → Space n} {Y : Ω → E} {p a b u w M : ℝ}

local notation "γ" => stdGaussian (Space n)
local notation "η" => stdGaussian E

def side (L : Ω → B) (T : Ω → α) (X : α → Space n) (Y : Ω → E) (t w : ℝ) :=
  disclosureInfo (μ.prod η) e (paired (fun z => inverseDev t • Y z) L) (T ∘ Prod.fst) X w

def extraLabel (L : Ω → B) (T : Ω → α) (X : α → Space n) (w : ℝ) :=
  paired (fun z => inverseDev w • X (T z)) L

omit [StandardBorelSpace α] [Nonempty α] in
theorem extra_meas (hl : Measurable L) (ht : Measurable T) (hx : Measurable X) (w : ℝ) :
    Measurable (extraLabel L T X w) :=
  ((((hx.comp ht).comp measurable_fst).const_smul (inverseDev w)).add measurable_snd).prodMk
    (hl.comp measurable_fst)

theorem side_exchange (hl : Measurable L) (ht : Measurable T) (hx : Measurable X)
    (hy : Measurable Y) (hm : ∀ i, ‖X i‖ ≤ M) (hi : MemLp Y 2 μ) (hw : 0 < w) (t : ℝ) :
    side e μ L T X Y t w =
      2 * (entropyGiven μ L (fun z => inverseDev w • X (T z)) -
        entropy (Measure.dirac (0 : Space n)) id) -
      2 * (entropyGiven μ L (fun z => inverseDev t • Y z) -
        entropyGiven (μ.prod γ) (extraLabel L T X w)
          (fun z => inverseDev t • Y z.1)) := by
  let V (z) := inverseDev w • X (T z)
  let U (z) := inverseDev t • Y z
  have hv : Measurable V := (hx.comp ht).const_smul (inverseDev w)
  have hu : Measurable U := hy.const_smul (inverseDev t)
  have hj : MemLp (X ∘ T) 2 μ :=
    MemLp.of_bound (hx.comp ht).aestronglyMeasurable M (ae_of_all _ fun z => hm (T z))
  have hs : Measurable (paired U L) :=
    ((hu.comp measurable_fst).add measurable_snd).prodMk (hl.comp measurable_fst)
  have he := averaged_reading e (μ := μ.prod η) hs (ht.comp measurable_fst) hx hm hw
  change side e μ L T X Y t w = 2 * (entropyGiven (μ.prod η) (paired U L) (V ∘ Prod.fst) -
    entropy (Measure.dirac (0 : Space n)) id) at he
  have hc := exchange hl hv hu (hj.const_smul (inverseDev w)) (hi.const_smul (inverseDev t))
  change side e μ L T X Y t w =
    2*(entropyGiven μ L V - entropy (Measure.dirac (0 : Space n)) id) -
    2*(entropyGiven μ L U - entropyGiven (μ.prod γ) (paired V L) (U ∘ Prod.fst))
  linarith only [he,hc]

variable [StandardBorelSpace Ω] [Nonempty Ω]

include b₀ in
theorem interval_change (hl : Measurable L) (ht : Measurable T) (hx : Measurable X)
    (hy : Measurable Y) (hm : ∀ i, ‖X i‖ ≤ M) (hi : MemLp Y 2 μ)
    (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w) (hu : 0 < u) :
    side e μ L T X Y b w - side e μ L T X Y b u ≤
      side e μ L T X Y a w - side e μ L T X Y a u +
      (b-a)*score (μ.prod γ) (extraLabel L T X w) (Y ∘ Prod.fst) p a := by
  have h₁ := (interval_drop b₀ (extra_meas hl ht hx w) (hy.comp measurable_fst)
    (hi.comp_fst γ) hp ha hab).2
  have h₂ := (interval_drop b₀ (extra_meas hl ht hx u) (hy.comp measurable_fst)
    (hi.comp_fst γ) hp ha hab).1
  have h₃ : 0 ≤ (b-a)*score (μ.prod γ) (extraLabel L T X u) (Y ∘ Prod.fst) p b :=
    mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg (fun _ => sq_nonneg _))
  have he := h₃.trans h₂
  rw [side_exchange e μ hl ht hx hy hm hi hw b,side_exchange e μ hl ht hx hy hm hi hu b,
    side_exchange e μ hl ht hx hy hm hi hw a,side_exchange e μ hl ht hx hy hm hi hu a]
  simp only [loss,Function.comp_apply] at h₁ he
  linarith only [h₁,he]

end Six.OutputError.Gaussian
