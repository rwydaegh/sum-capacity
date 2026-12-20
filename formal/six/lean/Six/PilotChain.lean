import Six.PilotCharge
import Six.FineSymmetry

/-! Conditional entropy for the two complementary blocks of a clean word.
The orthogonal change of coordinates has unit Jacobian. Conditioning on
the pilot then groups the original indices by their signal in the second
block, including repeated signals and indices of zero probability. -/

noncomputable section
namespace Six.PilotCharge

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Six.Label MeasureTheory Real Finset WithLp

variable {n : ℕ} (x : Word n) (d : Design x)

def unitCenters (i : x.I) := d.pilot (x.X i)

def pilotH := 2 * Entropy.entropy x.p (unitCenters x d) - d.dimK * (1 + log (2 * π))

def givenH (z : x.I → Space d.dimK) :=
  2 * (∫ y, gaussian d.symbol (pilotPrior x.p z d.code y).prob ∂output x.p z) -
    d.dimV * (1 + log (2 * π))

/-- The two coordinate maps together exhaust the ambient space. -/
def coordinates : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space d.dimK × Space d.dimV) := by
  let L : Space n →ₗᵢ[ℝ] WithLp 2 (Space d.dimK × Space d.dimV) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (d.pilot.prod d.part)
      norm_map' := by
        intro u
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [prod_norm_sq_eq_of_L2]
        exact d.orthogonal u }
  refine LinearIsometryEquiv.ofSurjective L ?_
  have h : Module.finrank ℝ (Space n) =
      Module.finrank ℝ (WithLp 2 (Space d.dimK × Space d.dimV)) := by
    rw [(WithLp.linearEquiv 2 ℝ (Space d.dimK × Space d.dimV)).finrank_eq, Module.finrank_prod]
    simpa only [Space, finrank_euclideanSpace_fin] using d.dims.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := L.toLinearMap)).mp L.injective

theorem coordinates_apply (u : Space n) :
    coordinates x d u = toLp 2 (d.pilot u, d.part u) := rfl

private theorem noise_factor (u : Space n) (y : Space d.dimK) (v : Space d.dimV) :
    GaussianList.pdf 1 ((coordinates x d).symm (toLp 2 (y,v)) - u) =
      GaussianList.pdf 1 (y - d.pilot u) * GaussianList.pdf 1 (v - d.part u) := by
  have hn : ‖(coordinates x d).symm (toLp 2 (y,v)) - u‖ ^ 2 =
      ‖y - d.pilot u‖ ^ 2 + ‖v - d.part u‖ ^ 2 := by
    rw [← (coordinates x d).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
      coordinates_apply, prod_norm_sq_eq_of_L2]
    rfl
  have hd : Module.finrank ℝ (Space n) =
      Module.finrank ℝ (Space d.dimK) + Module.finrank ℝ (Space d.dimV) := by
    simpa only [Space, finrank_euclideanSpace_fin] using d.dims.symm
  rw [GaussianList.pdf, GaussianList.pdf, GaussianList.pdf, hn, GaussianList.mass,
    GaussianList.mass, GaussianList.mass, hd, Nat.cast_add, add_div,
    rpow_add (by positivity : 0 < 2 * Real.pi * 1), neg_add, add_div, exp_add, div_mul_div_comm]

theorem pilot_density (y : Space d.dimK) (v : Space d.dimV) :
    pdf x.p x.X ((coordinates x d).symm (toLp 2 (y,v))) =
      pdf x.p (unitCenters x d) y *
        pdf (pilotPrior x.p (unitCenters x d) d.code y) d.symbol v := by
  change (∑ i, atom x.p x.X i _) = _ *
    ∑ j, atom (pilotPrior x.p (unitCenters x d) d.code y) d.symbol j v
  conv_rhs =>
    simp only [GaussianBlock.atom_eq, mul_sum, ← mul_assoc, pilotPrior_joint, sum_mul]
    rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (d.code i)]
  · rw [ite_eq_left rfl, d.signal, GaussianBlock.atom_eq, noise_factor,
      mul_assoc]
    rfl
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_mul]
  · simp

theorem integrable_given (z : x.I → Space d.dimK) :
    Integrable (fun y => gaussian d.symbol (pilotPrior x.p z d.code y).prob)
      (output x.p z) := by
  let : IsProbabilityMeasure (output x.p z) := output_probability x.p z
  exact integrable_posterior (output x.p z) (pilotPrior x.p z d.code)
    (pilotPrior_continuous x.p z d.code).measurable (FiniteLabels.continuousOn_entropy d.symbol)

private theorem row_value (y : Space d.dimK) :
    (∫ v : Space d.dimV, pdf x.p x.X ((coordinates x d).symm (toLp 2 (y,v))) *
        loss x.p x.X ((coordinates x d).symm (toLp 2 (y,v)))) =
      pdf x.p (unitCenters x d) y * loss x.p (unitCenters x d) y +
        pdf x.p (unitCenters x d) y *
          gaussian d.symbol (pilotPrior x.p (unitCenters x d) d.code y).prob := by
  let z := unitCenters x d
  let q := pilotPrior x.p z d.code y
  have he (v : Space d.dimV) :
      pdf x.p x.X ((coordinates x d).symm (toLp 2 (y,v))) *
        loss x.p x.X ((coordinates x d).symm (toLp 2 (y,v))) =
      pdf q d.symbol v * (pdf x.p z y * loss x.p z y) +
        pdf x.p z y * (pdf q d.symbol v * loss q d.symbol v) := by
    unfold loss
    rw [pilot_density, Real.log_mul (pdf_pos _ _ _).ne' (pdf_pos _ _ _).ne']
    dsimp only [q,z]
    ring
  simp_rw [he]
  rw [integral_add ((integrable_pdf q d.symbol).mul_const _)
      ((integrable_pdf_loss q d.symbol d.symbol).const_mul _),
    integral_mul_const, integral_pdf, one_mul, integral_const_mul, gaussian_eq]
  rfl

theorem joint_entropy :
    Entropy.entropy x.p x.X =
      Entropy.entropy x.p (unitCenters x d) +
        ∫ y, gaussian d.symbol (pilotPrior x.p (unitCenters x d) d.code y).prob
          ∂output x.p (unitCenters x d) := by
  let e := (MeasurableEquiv.toLp 2 (Space d.dimK × Space d.dimV)).trans
    (coordinates x d).symm.toMeasurableEquiv
  have he : MeasurePreserving e :=
    (coordinates x d).symm.measurePreserving.comp (volume_preserving_toLp _ _)
  let f := fun u => pdf x.p x.X u * loss x.p x.X u
  have hi : Integrable (f ∘ e) (volume.prod volume) :=
    he.integrable_comp_of_integrable (integrable_pdf_loss x.p x.X x.X)
  refine ((integral_prod (f ∘ e) hi).symm.trans (he.integral_comp' f)).symm.trans ?_
  rw [integral_output,
    Entropy.entropy, ← integral_add (integrable_pdf_loss x.p _ _)
      ((integrable_output _ _ _).mp (integrable_given x d _))]
  exact integral_congr_ae (ae_of_all _ (row_value x d))

/-- The entropy difference of the full clean word and the pilot equals
the averaged conditional entropy of the coded coordinates. -/
theorem pilot_chain : x.H 1 - pilotH x d = givenH x d (unitCenters x d) := by
  have hd : (n : ℝ) = d.dimK + (d.dimV : ℝ) := by exact_mod_cast d.dims.symm
  rw [Word.H_one, joint_entropy x d, pilotH, givenH, hd]
  ring

end Six.PilotCharge
