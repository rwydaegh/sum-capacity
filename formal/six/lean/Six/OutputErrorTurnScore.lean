import Six.OutputErrorIsometry
import Six.OutputErrorForget

/-! # The pilot score in the basis used at the receiver

The direct sender is sampled independently of the interferer. The
label can use its entire data and the disclosed private reading,
pilot and mean reading of the interferer.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E F Ω Ξ B C : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [MeasurableSpace B] [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (e : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} {L : Ω → B} {p t : ℝ}

local notation "γ" => stdGaussian E
local notation "η" => stdGaussian F
local notation "ρ" => μ.prod ν
local notation "M" => Measure.prod (μ.prod ν) η
local notation "Y" => (e ∘ X ∘ (@Prod.fst Ω Ξ))

def withLetter (L : Ω → B) (k : B × Ξ → C) (z : Ω × Ξ) := k (L z.1,z.2)

set_option maxHeartbeats 550000 in
theorem turn_score (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)
    (p : ℝ) (ht : 0 < t) {k : B × Ξ → C} (hk : Measurable k) :
    score ρ (withLetter L k) Y p t ≤ score μ L X p t := by
  let W := withLetter L k
  let S := field μ L X t
  have hw : Measurable W := hk.comp ((hl.comp measurable_fst).prodMk measurable_snd)
  have hy : Measurable Y := e.continuous.measurable.comp (hx.comp measurable_fst)
  have hr : Measurable (record L X t) := (hl.comp measurable_fst).prodMk
    (((hx.comp measurable_fst).const_smul (inverseDev t)).add measurable_snd)
  have hs : MemLp S 2 (μ.prod γ) := field_lp μ hl hx t
  have hh := turn_tests (ν := ν) e (field_tests μ hl hx t) hr hs
  let G (z : (B × E) × Ξ) := (k (z.1.1,z.2),e z.1.2)
  have hg : Measurable G :=
    (hk.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (e.continuous.measurable.comp measurable_fst.snd)
  have hu : Tests M (record W Y t) (turnField e S) Prod.snd := by
    have he : record W Y t =
        G ∘ (fun z : (Ω × Ξ) × F => (record L X t (turnSample e z).1,z.1.2)) := by
      funext z
      simp only [G,record,turnSample,Function.comp_apply,W,withLetter,map_add,map_smul,
        LinearIsometryEquiv.apply_symm_apply]
    rw [he]
    exact hh.forget hg
  let A (z : (Ω × Ξ) × F) := (1/(p+t)) • (Y z.1 + √t • z.2)
  have hz : MemLp (fun z : (Ω × Ξ) × F => z.2) 2 M := IsGaussian.memLp_two_id.comp_snd ρ
  have hY : MemLp Y 2 ρ :=
    (hi.comp_fst ν).continuousLinearMap_comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have ha : MemLp A 2 M := ((hY.comp_fst η).add (hz.const_smul (√t))).const_smul (1/(p+t))
  let J := condDistrib id W ρ
  let H (z : C × F) := inverseDev t • mixed J (fun x => inverseDev t • Y x) z -
    (1/(p+t)) • (√t • z.2)
  have hH : Measurable H :=
    ((mixed_meas J (fun x => inverseDev t • Y x) (hy.const_smul (inverseDev t))).const_smul
      (inverseDev t)).sub ((measurable_snd.const_smul (√t)).const_smul (1/(p+t)))
  have hb (z) : inverseDev t • field ρ W Y t z - A z = H (record W Y t z) := by
    have hq : √t • (inverseDev t • Y z.1 + z.2) = Y z.1 + √t • z.2 := by
      rw [smul_add,smul_smul,show √t*inverseDev t = 1 from mul_inv_cancel₀ (sqrt_pos.mpr ht).ne',
        one_smul]
    change _ = inverseDev t • field ρ W Y t z - (1/(p+t)) •
      (√t • (inverseDev t • Y z.1 + z.2))
    rw [hq]
  exact (relative_tests hu (field_tests ρ hw hy t) (turn_lp e hs)
    (field_lp ρ hw hy t) ha (inverseDev t) hH hb).trans_eq (turn_energy e hs hi p t)

end Six.OutputError.Gaussian
