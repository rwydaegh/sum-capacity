import Six.SyncProbe
import Six.SyncProbeRows
import Six.SyncProbeMeasurable
import Six.SyncJoinChoices
import Six.SyncJoinObserved

/-! Two uses of the same low displacement estimate. The first is
weighted by the clock derivative. The second pays the displacement
part of the innovation on the central interval. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open SyncJoin Sync MMSE ShiftLaw SyncComplement SyncSeparation

variable {b : Base} {r : Margin b} {ε : ℝ} {a : Accuracy r ε}
    (s : Setup n m) (X Z : Word (n+m)) {S : Finset (Fin (n+m))}
    {P β δ A M C σ : ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    (h : s.Bounds a S P β δ A M C I g σ)
    (hm : ∀ u, (∑ i, Z.p.prob i * exp ⟪u,SyncLabel.displacement s.L Z i⟫) ≤
      exp (a.K*‖u‖^2/2)) {w : ℝ}

local notation "E" => SyncLabel.power s.L Z
local notation "W" => Setup.highLoss n m Z
local notation "p" => mix X.p Z.p
local notation "γ" => stdGaussian (Space (n+m))
local notation "U" => s.pairInput r.lam X Z w
local notation "V" => s.secondInput r.lam X Z w
local notation "K" => s.directHeat r.lam w
local notation "O" => s.oppositeHeat r.lam w
local notation "Y" => SyncProject.star U K β
local notation "F" => SyncProject.posterior p U V K β
local notation "R" => rowCost s r.lam X Z β w

include h hm in
theorem partial_cost (hw : w ∈ I) :
    (∑ i ∈ S, (R) i) ≤ δ * (E + W) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => row_nonneg _ _ _ _ _ _ _)) ?_
  exact probe_of_bounds s r.lam w X Z a.hK.le h.lower_strict h.upper_strict
    h.probe_strict h.beta h.noisy h.cheap hm
    (fun i => ⟨s.positive_direct r.lam (h.inside hw) i,h.direct w hw i⟩)
    (h.opposite w hw) h.large

set_option maxHeartbeats 600000 in
include h hm in
theorem prediction_cost (hw : w ∈ I) :
    s.predictionCost r.lam X Z β S w ≤ A * δ * (E + W) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_cost s X Z h hm hw) h.weight_pos)
  rw [mul_sum]
  unfold Setup.predictionCost Setup.atCost
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j,_,rfl⟩ := mem_map.mp (h.low hi)
  let t := (O) (Fin.castAdd m j) - s.firstScale r.lam w (Fin.castAdd m j)
  let l := Fin.castAdd m j
  have he := row_scale s r.lam X Z β w j (s.positive_opposite r.lam (h.inside hw) l) t
  change s.priceRate r.lam w l * (∑ a, (p).prob a * ∫ z,
    (t * (F) l ((Y) a+z))^2 ∂γ) ≤ A * (R) l
  have he' : (∑ a, (p).prob a * ∫ z, (t * (F) l ((Y) a+z))^2 ∂γ) =
      t^2/(s.a j * (O) l) * (R) l := he
  rw [he',← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (h.weight w hw j hi) (row_nonneg _ _ _ _ _ _ _)

set_option maxHeartbeats 600000 in
include h hm in
theorem innovation_cost {d : ℝ} (hw : w ∈ J) (hs : s.Speeds r.lam w d) :
    (∑ i ∈ S, ((O) i)^2 * ∑ j, (p).prob j *
      ∫ z, ((F) i ((Y) j+z))^2 ∂γ) ≤ 5 * δ * (E + W) := by
  have hw' := h.covers (J_wide hw)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_cost s X Z h hm hw') (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j,_,rfl⟩ := mem_map.mp (h.low hi)
  let l := Fin.castAdd m j
  have hp := s.positive_opposite r.lam (h.inside hw') l
  have he : (∑ a, (p).prob a * ∫ z, ((F) l ((Y) a+z))^2 ∂γ) =
      1/(s.a j * (O) l) * (R) l := by
    have hu := row_scale s r.lam X Z β w j hp 1
    simp only [one_mul,one_pow] at hu
    exact hu
  change ((O) l)^2 * (∑ a, (p).prob a * ∫ z, ((F) l ((Y) a+z))^2 ∂γ) ≤ 5 * (R) l
  rw [he,← mul_assoc,← mul_div_assoc,mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (row_nonneg _ _ _ _ _ _ _)
  rw [div_le_iff₀ (mul_pos (s.a_pos j) hp),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.large j,(hs.heat l).2]) hp.le

include h hm in
theorem prediction_integrable :
    IntegrableOn (s.predictionCost r.lam X Z β S) I := by
  have hc : IntegrableOn (fun _ => A*δ*(E+W)) I := integrableOn_const h.finite
  have hs := (s.predictionCost_meas r.lam X Z β S h.positive).mono_measure
    (Measure.restrict_mono h.inside le_rfl)
  refine Integrable.mono' hc hs (ae_restrict_of_forall_mem h.interval fun u hu => ?_)
  have hn : 0 ≤ s.predictionCost r.lam X Z β S u :=
    s.cost_nn r.lam X Z β S u (h.inside hu) (s.testD r.lam X Z β u)
  rw [Real.norm_of_nonneg hn]
  exact prediction_cost s X Z h hm hu

include h hm in
theorem prediction_total :
    (∫ u in I, s.predictionCost r.lam X Z β S u) ≤ a.δ'^2/2 * (E + W) := by
  have he : 0 ≤ E := by
    rw [SyncLabel.power_eq]
    exact energy_nonneg Z.p (SyncLabel.displacement s.L Z)
  have hc : IntegrableOn (fun _ => A*δ*(E+W)) I := integrableOn_const h.finite
  have hn : ∀ᵐ u ∂volume.restrict I, 0 ≤ s.predictionCost r.lam X Z β S u :=
    ae_restrict_of_forall_mem h.interval fun u hu =>
      s.cost_nn r.lam X Z β S u (h.inside hu) (s.testD r.lam X Z β u)
  have ht := integral_mono_of_nonneg hn hc (ae_restrict_of_forall_mem h.interval
    (fun _ hu => prediction_cost s X Z h hm hu))
  rw [setIntegral_const,smul_eq_mul] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h.small
    (add_nonneg he (high_loss_nn Z))))
  exact le_of_eq (by ring)

end Six.SyncProbe
