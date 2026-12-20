import Six.PilotClean

/-!
# Refinement at an intermediate pilot variance

After normalization the two pilot comparisons use the same posterior
kernel construction, with relative variances τ and θ / τ. The label
is drawn only from the original early posterior.
-/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Letters.InformationDerivative
open Six.Label Six.Comparison
open MeasureTheory ProbabilityTheory Real Finset

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)

def midCenters (τ : ℝ) := units (√τ) (unitCenters x d)

def midPrior (τ : ℝ) (y : Space d.dimK) :=
  pilotPrior x.p (midCenters x d τ) d.code y

def midLaw (τ : ℝ) := output x.p (midCenters x d τ)

instance mid_probability (τ : ℝ) : IsProbabilityMeasure (midLaw x d τ) :=
  output_probability _ _

theorem midPrior_meas (τ : ℝ) : Measurable (fun y => (midPrior x d τ y).prob) :=
  (pilotPrior_continuous x.p (midCenters x d τ) d.code).measurable

def lateBonus (τ t : ℝ) :=
  (∫ y, gaussian (units (√t) d.symbol) (cleanPrior x d y).prob ∂cleanLaw x d) -
  (∫ y, gaussian (units (√t) d.symbol) (midPrior x d τ y).prob ∂midLaw x d τ)

def earlyBonus (τ t : ℝ) :=
  (∫ y, gaussian (units (√t) d.symbol) (midPrior x d τ y).prob ∂midLaw x d τ) -
  (∫ y, gaussian (units (√t) d.symbol) (prior x k d y).prob ∂law x k d)

def midInfo (τ t : ℝ) :=
  2 * ((∫ y, gaussian (units (√t) d.symbol) (midPrior x d τ y).prob ∂midLaw x d τ) -
    ∫ y, ∑ a, (s y).weight.prob a * gaussian (units (√t) d.symbol) ((s y).post a).prob
      ∂law x k d)

theorem bonus_split (τ t : ℝ) :
    bonus x k d t = lateBonus x d τ t + earlyBonus x k d τ t := by
  unfold bonus lateBonus earlyBonus
  ring

variable {τ : ℝ}

include k in
theorem lateRefinement (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ κ : Kernel (Space d.dimK) (Space d.dimK), IsMarkovKernel κ ∧
      (κ ∘ₘ cleanLaw x d) = midLaw x d τ ∧
      ∀ᵐ u ∂cleanLaw x d, ∀ i, (∫ y, (midPrior x d τ y).prob i ∂κ u) =
        (cleanPrior x d u).prob i :=
  refinement x {k with θ := τ, θ_nonneg := hτ.le, θ_le := hτ1} d hτ

include k in
theorem lateBonus_bounds (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∀ t, 0 ≤ lateBonus x d τ t) ∧ AntitoneOn (lateBonus x d τ) (Set.Ioi 0) := by
  obtain ⟨κ, _, hm, hb⟩ := lateRefinement x k d hτ hτ1
  have hp : Measurable (fun y => (cleanPrior x d y).prob) :=
    (pilotPrior_continuous x.p (unitCenters x d) d.code).measurable
  exact conditional_bonus d.symbol hp (midPrior_meas x d τ) hm hb

private def rescaled (τ : ℝ) : Word n where
  I := x.I
  p := x.p
  X := units (√τ) x.X
  centered := by
    simp only [units, smul_comm _ (√τ)⁻¹, ← smul_sum, x.centered, smul_zero]

/-- Rescaling preserves the code because the scale factor is nonzero. -/
private def rescaledDesign (hτ : 0 < τ) : Design (rescaled x τ) where
  dimK := d.dimK
  dimV := d.dimV
  count := d.count
  pilot := d.pilot
  part := d.part
  dims := d.dims
  orthogonal := d.orthogonal
  code := d.code
  symbol := units (√τ) d.symbol
  unique := by
    intro i j h
    apply d.unique
    have hu := congrArg (fun z => √τ • z) h
    simpa only [units, smul_inv_smul₀ (sqrt_pos.mpr hτ).ne'] using hu
  signal := by
    intro i
    change x.I at i
    change (√τ)⁻¹ • d.symbol (d.code i) = d.part ((√τ)⁻¹ • x.X i)
    rw [d.signal, map_smul]
  basis := d.basis
  Q := d.Q

theorem earlyRefinement (hθ : 0 < k.θ) (hθτ : k.θ ≤ τ) :
    ∃ κ : Kernel (Space d.dimK) (Space d.dimK), IsMarkovKernel κ ∧
      (κ ∘ₘ midLaw x d τ) = law x k d ∧
      ∀ᵐ u ∂midLaw x d τ, ∀ i, (∫ y, (prior x k d y).prob i ∂κ u) =
        (midPrior x d τ u).prob i := by
  have hτ := hθ.trans_le hθτ
  have hr := div_pos hθ hτ
  let k' : Constants := {k with θ := k.θ / τ, θ_nonneg := hr.le, θ_le := (div_le_one hτ).mpr hθτ}
  let z := rescaled x τ
  let D := rescaledDesign x d hτ
  have hz : (fun i => D.pilot (z.X i)) = midCenters x d τ := by
    funext i
    exact map_smul d.pilot _ _
  have hw : centers z k' D = centers x k d := by
    change units (√(k.θ / τ)) (fun i => D.pilot (z.X i)) = _
    rw [hz]
    funext i
    change (√(k.θ / τ))⁻¹ • (√τ)⁻¹ • unitCenters x d i = (√k.θ)⁻¹ • unitCenters x d i
    rw [smul_smul, ← mul_inv, sqrt_div hθ.le, div_mul_cancel₀ _ (sqrt_pos.mpr hτ).ne']
  have hh := refinement z k' D hr
  unfold cleanLaw cleanPrior law prior at hh
  rw [hz, hw] at hh
  exact hh

theorem earlyBonus_bounds (hθ : 0 < k.θ) (hθτ : k.θ ≤ τ) :
    (∀ t, 0 ≤ earlyBonus x k d τ t) ∧ AntitoneOn (earlyBonus x k d τ) (Set.Ioi 0) := by
  obtain ⟨κ, _, hm, hb⟩ := earlyRefinement x k d hθ hθτ
  have hq : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  exact conditional_bonus d.symbol (midPrior_meas x d τ) hq hm hb

variable (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob))

include hw hp in
theorem bU_mid (τ t : ℝ) :
    bU x k d s t = midInfo x k d s τ t + 2 * lateBonus x d τ t := by
  rw [bU_eq x k d s hw hp]
  unfold midInfo lateBonus
  ring

include hw hp in
theorem midInfo_eq (τ t : ℝ) :
    midInfo x k d s τ t = (∫ y, outputInfo x k d s t y ∂law x k d) +
      2 * earlyBonus x k d τ t := by
  have he := bU_mid x k d s hw hp τ t
  rw [bU, bonus_split x k d τ] at he
  linarith only [he]

include hw hp in
theorem midInfo_anti (hθ : 0 < k.θ) (hθτ : k.θ ≤ τ) :
    AntitoneOn (midInfo x k d s τ) (Set.Ioi 0) := by
  intro t ht u hu htu
  rw [midInfo_eq x k d s hw hp, midInfo_eq x k d s hw hp]
  exact add_le_add (output_anti x k d s hw hp ht hu htu)
    (mul_le_mul_of_nonneg_left ((earlyBonus_bounds x k d hθ hθτ).2 ht hu htu) (by norm_num))

theorem midInfo_le_bU (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) (t : ℝ) :
    midInfo x k d s τ t ≤ bU x k d s t := by
  rw [bU_mid x k d s hw hp τ t]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((lateBonus_bounds x k d hτ hτ1).1 t))

theorem midInfo_chain (hθ : 0 < k.θ) (hθτ : k.θ ≤ τ)
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) {t : ℝ} (ht : 1 ≤ t) :
    midInfo x k d s τ t ≤ bU x k d s 1 - 2 * lateBonus x d τ 1 := by
  rw [bU_mid x k d s hw hp τ 1, add_sub_cancel_right]
  exact midInfo_anti x k d s hw hp hθ hθτ (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (one_pos.trans_le ht)) ht

end Six.PilotCharge
