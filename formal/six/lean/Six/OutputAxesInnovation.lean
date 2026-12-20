import Six.OutputAxesCanonical

/-! The unused innovation in the two successive high pilot noises.
The observed innovation is fixed by the disclosed pilot and its tag.
The orthogonal one is independent even after keeping the private
letter and the full noise in the residual reading. -/

noncomputable section
namespace Six.OutputSecond.Canonical

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  PilotCharge Comparison OutputError OutputError.Pilot
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n b : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (E : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b)
    (D ξ : ℝ)

local notation "A" => Space G.dimV
local notation "B" => Space b
local notation "γ" => stdGaussian B
local notation "ν" => Measure.prod (cleanLaw y k G s h S) (stdGaussian A)
local notation "Ω" => State y G S b
local notation "μ" => sample y k G s h S b
local notation "T" => Side y G S b
local notation "Λ" => Tag y G
local notation "C" => data y k G s S E D ξ
local notation "L" => label y G S b
local notation "I" => letter y G S b
local notation "Z" => privateNoise y G S b
local notation "S₀" => (fun z : Ω => (C z,L z))
local notation "J" => (fun z : Ω => ((S₀ z,I z),Z z))
local notation "X" => first y k G S E
local notation "Y" => early y k G S E
local notation "τ" => (1-k.θ)
local notation "W" => (fun z : Ω => Prod.snd (orient τ D z))

def saved (z : T × Λ) :=
  Y z.2 + (τ / √(τ+D)) • ((√(τ+D))⁻¹ • (z.1.2.1 - Y z.2))

theorem saved_meas : Measurable (saved y k G S E D) := by
  have hm := early_meas y k G S E
  unfold saved
  fun_prop

theorem saved_eq (ht : k.θ < 1) (hd : 0 < D) (z : Ω) :
    X z = √(v₀ k.θ D) • W z + saved y k G S E D (S₀ z) := by
  have ht' := sub_pos.mpr ht
  have ha := after_extra ht' hd (Y (L z)) (z.1.2,z.2)
  have he : √(v₀ k.θ D) = postDev τ D := by
    rw [v₀,one_div,one_div,← postDev_sq ht' hd,sqrt_sq (postDev_pos ht' hd).le]
  change Y (L z) + √τ • z.1.2 = √(v₀ k.θ D) • (noises τ D (z.1.2,z.2)).2 +
    (Y (L z) + (τ / √(τ+D)) • ((√(τ+D))⁻¹ •
      (Y (L z) + √τ • z.1.2 + √D • z.2 - Y (L z))))
  rw [ha.1,add_sub_cancel_left,inv_smul_smul₀ (sqrt_pos.mpr (add_pos ht' hd)).ne',
    he,add_comm (postDev τ D • _)]
  exact ha.2.1

private def retainedView (z : Base y G S × B) :=
  let c := ((cleanSide y k G S z.1.1).1,
    E (cleanHigh y k G S z.1.1) + √(τ+D) • z.2,meanRead y k G s S ξ z.1)
  (((c,cleanTag y G S z.1.1),z.1.1.1.1.2.2),z.1.1.2)

include h in
private theorem retained_meas : Measurable (retainedView y k G s S E D ξ) := by
  have hm := mean_meas y k G s h S ξ
  have hl := clean_side_meas y k G S
  have he := clean_high_meas y k G S
  have he' := E.continuous.measurable
  have ht := clean_tag_meas y G S
  unfold retainedView
  fun_prop

private theorem retained_eq (ht : k.θ < 1) (hd : 0 < D) :
    retainedView y k G s S E D ξ ∘ Prod.fst ∘ orient τ D = J := by
  funext z
  have ha := after_extra (sub_pos.mpr ht) hd (Y (L z)) (z.1.2,z.2)
  exact Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ha.1.symm rfl)) rfl) rfl) rfl

theorem innovation (ht : k.θ < 1) (hd : 0 < D) :
    ∃ (R : Ω → B) (M : T × Λ → B),
      MeasurePreserving R μ γ ∧ IndepFun R J μ ∧ Measurable M ∧
      MemLp (M ∘ S₀) 2 μ ∧
      ∀ z, X z = √(v₀ k.θ D) • R z + M (S₀ z) := by
  let M := saved y k G S E D
  have hg := retained_meas y k G s h S E D ξ
  have hh : MeasurePreserving (orient τ D) μ (((ν).prod γ).prod γ) :=
    orient_preserves (EuclideanSpace.basisFun (Fin b) ℝ) ν (sub_pos.mpr ht) hd
  have h₁ : MeasurePreserving (Prod.fst ∘ orient τ D) μ ((ν).prod γ) :=
    measurePreserving_fst.comp hh
  have h₂ : MeasurePreserving W μ γ := measurePreserving_snd.comp hh
  have hp := (indepFun_iff_hasLaw_prodMk_prod h₁.hasLaw h₂.hasLaw).mpr hh.hasLaw
  have hi : IndepFun W J μ := by
    rw [← retained_eq y k G s S E D ξ ht hd]
    exact (hp.comp hg measurable_id).symm
  have he := saved_eq y k G s S E D ξ ht hd
  refine ⟨W,M,h₂,hi,saved_meas y k G S E D,?_,he⟩
  have hm : M ∘ S₀ = fun z => X z - √(v₀ k.θ D) • W z := by
    funext z
    rw [he,add_sub_cancel_left]
    rfl
  rw [hm]
  have hw : MemLp W 2 μ := (show MemLp id 2 γ from IsGaussian.memLp_two_id).comp_measurePreserving h₂
  exact (first_lp y k G s h S E).sub (hw.const_smul (√(v₀ k.θ D)))

end Six.OutputSecond.Canonical
