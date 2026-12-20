import Six.OutputErrorCleanScore
import Six.OutputErrorPilotBound
import Six.OutputErrorForget

/-! # The private score pays for the predictor as well

Forgetting the private unit reading leaves the experiment used in
the short precision interval. Its conditional Gaussian score is a
projection of the score with this reading retained.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin F.dimK)))
local notation "A" => Space F.dimV
local notation "γ" => stdGaussian A
local notation "η" => stdGaussian U
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "ρ" => SyncJoin.source x k F s h
local notation "P" => SyncJoin.pilot x k F
local notation "T" => (stateTag x F ∘ (@Prod.fst (SyncJoin.Source x F) U))
local notation "μ" => Measure.prod (Measure.prod ρ η) γ
local notation "ν" => Measure.prod (cleanLaw x k F s h S) γ
local notation "L" => loData e S P (1-k.θ)
local notation "H" => hiData e S P
local notation "G" => tagMean x k F s

theorem coarse_le (ht : k.θ < 1) (p w : ℝ) :
    coarseScore x k F s h S (p+k.θ) w ≤ fullScore x k F s h S p w := by
  let : Nonempty (Fin F.count) := Six.Label.nonempty_of_law (prior x k F 0)
  let f (z : CleanState x F S × A) := (z.1.1,z.2)
  have hf : MeasurePreserving f ν μ :=
    measurePreserving_fst.prod (MeasurePreserving.id γ)
  let D := paired (scaledMean x k F s S w) (cleanSide x k F S)
  have hd : Measurable D :=
    (((mean_meas x k F s h S w).comp measurable_fst).add measurable_snd).prodMk
      ((clean_side_meas x k F S).comp measurable_fst)
  let g (z : A × U × A) := (z.1,z.2.1)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst
  have he : g ∘ D = extraLabel L T G w ∘ f := rfl
  have hl := extra_meas (low_meas x k F S) ((stateTag_meas x F).comp measurable_fst)
    (tagMean_meas x k F s h) w
  exact score_pull_refine μ (f := f) hl ((high_meas x k F S).comp measurable_fst)
    ((high_lp x k F s h S).comp_fst γ) (p+k.θ) (sub_pos.mpr ht) hd hf hg he

theorem risk_from_score {p K ξ : ℝ}
    (hp : 0 ≤ p) (hg : 0 < v.g) (hθ : 0 < k.θ) (ht : k.θ < 1)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hx : v.g*v.r ≤ ξ/8)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂PilotCharge.law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (hK : 0 ≤ K) (hscore : fullScore x k F s h S p (1+ξ/4) ≤ K * M v i j) :
    pilotRisk x k F s h S ξ ≤ meanRate ξ k.res K * (1+d v.g) * M v i j :=
  pilot_bound x k F s h S (add_nonneg hp hθ.le) hg hθ ht hξ hξ' hx hJ hD hres hK
    ((coarse_le x k F s h S ht p (1+ξ/4)).trans hscore)

end Six.OutputError.Pilot
