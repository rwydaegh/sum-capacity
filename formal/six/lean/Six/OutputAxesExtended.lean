import Six.OutputAxesInnovation

/-! The second high innovation stays independent of the entire
underlying trial, including the transmitted index before sampling
its posterior letter. -/

noncomputable section
namespace Six.OutputSecond.Canonical

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  PilotCharge Comparison OutputError OutputError.Pilot
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (b : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (f : Ω → Base y G S)

local notation "A" => Space G.dimV
local notation "B" => Space b
local notation "γ" => stdGaussian B
local notation "ν" => Measure.prod (cleanLaw y k G s h S) (stdGaussian A)
local notation "Ψ" => (Ω × B) × B
local notation "μ" => Measure.prod (Measure.prod ρ γ) γ

def lift (z : Ψ) : State y G S b := ((f z.1.1,z.1.2),z.2)

local notation "F" => lift y G S b f

theorem lift_law (hf : MeasurePreserving f ρ ν) :
    MeasurePreserving F μ (sample y k G s h S b) :=
  (hf.prod (MeasurePreserving.id γ)).prod (MeasurePreserving.id γ)

variable {b}
variable (E : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b) (D ξ : ℝ)

local notation "C" => data y k G s S E D ξ
local notation "L" => label y G S b
local notation "S₀" => (fun z : Ψ => (C (F z),L (F z)))
local notation "J" => (fun z : Ψ => (S₀ z,Prod.fst (Prod.fst z)))
local notation "X" => first y k G S E
local notation "Y" => early y k G S E
local notation "τ" => (1-k.θ)
local notation "W" => (fun z : Ψ => Prod.snd (orient τ D z))
local notation "M" => saved y k G S E D

private def publicView (z : Ω × B) :=
  let c := ((cleanSide y k G S (f z.1).1).1,
    E (cleanHigh y k G S (f z.1).1) + √(τ+D) • z.2,meanRead y k G s S ξ (f z.1))
  ((c,cleanTag y G S (f z.1).1),z.1)

include h in
private theorem public_meas (hf : Measurable f) :
    Measurable (publicView y k G s S f E D ξ) := by
  have hm := mean_meas y k G s h S ξ
  have hl := clean_side_meas y k G S
  have he := clean_high_meas y k G S
  have he' := E.continuous.measurable
  have ht := clean_tag_meas y G S
  unfold publicView
  fun_prop

theorem innovation_over (hf : MeasurePreserving f ρ ν) (ht : k.θ < 1) (hd : 0 < D) :
    MeasurePreserving W μ γ ∧ IndepFun W J μ ∧ Measurable M ∧
      MemLp (M ∘ S₀) 2 μ ∧
      ∀ z, X (F z) = √(v₀ k.θ D) • W z + M (S₀ z) := by
  have hg := public_meas y k G s h S f E D ξ hf.measurable
  have hh : MeasurePreserving (orient τ D) μ μ :=
    orient_preserves (EuclideanSpace.basisFun (Fin b) ℝ) ρ (sub_pos.mpr ht) hd
  have h₁ : MeasurePreserving (Prod.fst ∘ orient τ D) μ (ρ.prod γ) :=
    measurePreserving_fst.comp hh
  have h₂ : MeasurePreserving W μ γ := measurePreserving_snd.comp hh
  have hp := (indepFun_iff_hasLaw_prodMk_prod h₁.hasLaw h₂.hasLaw).mpr hh.hasLaw
  have hi : IndepFun W J μ := by
    have hu : publicView y k G s S f E D ξ ∘ Prod.fst ∘ orient τ D = J := by
      funext z
      have ha := after_extra (sub_pos.mpr ht) hd (Y (L (F z))) (z.1.2,z.2)
      exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ha.1.symm rfl)) rfl) rfl
    rw [← hu]
    exact (hp.comp hg measurable_id).symm
  have he (z) : X (F z) = √(v₀ k.θ D) • W z + M (S₀ z) :=
    saved_eq y k G s S E D ξ ht hd (F z)
  refine ⟨h₂,hi,saved_meas y k G S E D,?_,he⟩
  have hm : M ∘ S₀ = fun z => X (F z) - √(v₀ k.θ D) • W z := by
    funext z
    rw [he,add_sub_cancel_left]
    rfl
  rw [hm]
  have hw : MemLp W 2 μ :=
    (show MemLp id 2 γ from IsGaussian.memLp_two_id).comp_measurePreserving h₂
  have hx := (first_lp y k G s h S E).comp_measurePreserving (lift_law y k G s h S b ρ f hf)
  exact hx.sub (hw.const_smul (√(v₀ k.θ D)))

end Six.OutputSecond.Canonical
