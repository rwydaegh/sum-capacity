import Six.PathData
import Six.HeatScore

/-! Complete the score square on a finite alphabet with independent
Gaussian noise. The residual score and the output score both project
the same scaled noise, first inside a class and then across classes. -/

noncomputable section

namespace Six.PathFlow

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "γ" => stdGaussian (Space n)

private abbrev Sample (ι : Type) (n : ℕ) := ι → Space n → Space n

private def bracket (p : Law ι) (F G : Sample ι n) : ℝ :=
  ∑ i, p.prob i * ∫ x, ⟪F i x, G i x⟫ ∂γ

private def FiniteEnergy (F : Sample ι n) := ∀ i, MemLp (F i) 2 γ

private theorem bracket_comm (p : Law ι) (F G : Sample ι n) :
    bracket p F G = bracket p G F := by
  simp only [bracket, real_inner_comm (F _ _) (G _ _)]

private theorem bracket_smul (p : Law ι) (a : ℝ) (F G : Sample ι n) :
    bracket p (a • F) G = a * bracket p F G := by
  simp only [bracket, Pi.smul_apply, real_inner_smul_left, integral_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem bracket_step (p : Law ι) (a : ℝ) {F G H : Sample ι n}
    (hF : FiniteEnergy F) (hG : FiniteEnergy G) (hH : FiniteEnergy H) :
    bracket p (F - a • G) H = bracket p F H - a * bracket p G H := by
  rw [← bracket_smul]
  unfold bracket
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_left]
  rw [integral_sub (Heat.pair_int (hF i) (hH i))
    (Heat.pair_int (f := fun x => a • G i x) ((hG i).const_smul a) (hH i)), mul_sub]

private theorem energy_step (p : Law ι) (a : ℝ) {F G : Sample ι n}
    (hF : FiniteEnergy F) (hG : FiniteEnergy G) :
    bracket p (F - a • G) (F - a • G) =
      bracket p F F - 2*a*bracket p G F + a^2*bracket p G G := by
  have he : FiniteEnergy (F - a • G) := fun i => (hF i).sub ((hG i).const_smul a)
  rw [bracket_step p a hF hG he, bracket_comm p F, bracket_comm p G,
    bracket_step p a hF hG hF, bracket_step p a hF hG hG, bracket_comm p F G]
  ring

private theorem expand (p : Law ι) (a B : ℝ) {S F Q : Sample ι n}
    (hS : FiniteEnergy S) (hF : FiniteEnergy F) (hQ : FiniteEnergy Q)
    (hFS : bracket p F S = bracket p S S) (hFQ : bracket p F Q = 0) :
    bracket p (S - a • F - B⁻¹ • Q) (S - a • F - B⁻¹ • Q) =
      bracket p S S - 2*a*bracket p S S - 2/B*bracket p S Q +
        a^2*bracket p F F + bracket p Q Q/B^2 := by
  have he : FiniteEnergy (S - a • F) := fun i => (hS i).sub ((hF i).const_smul a)
  rw [energy_step p _ he hQ, energy_step p a hS hF, bracket_comm p Q,
    bracket_step p a hS hF hQ, hFS, hFQ]
  ring

private def noise (t : ℝ) : Sample ι n := fun _ x => (√t)⁻¹ • x

private def fixed (v : ι → Space n) : Sample ι n := fun i _ => v i

private def response (p : Law ι) (z : ι → Space n) (t : ℝ) : Sample ι n :=
  fun i x => (√t)⁻¹ • score p (units (√t) z) (units (√t) z i + x)

private theorem response_finite (p : Law ι) (z : ι → Space n) (t : ℝ) :
    FiniteEnergy (response p z t) := fun i =>
  (Heat.S_lp p (units (√t) z) i).const_smul (√t)⁻¹

private theorem response_test (p : Law ι) (z : ι → Space n) (t : ℝ)
    (g : Space n → Space n) (hg : ∀ i, MemLp (fun x => g (units (√t) z i + x)) 2 γ) :
    bracket p (response p z t) (fun i x => g (units (√t) z i + x)) =
    bracket p (noise t) (fun i x => g (units (√t) z i + x)) := by
  let f : Sample ι n := fun i x => score p (units (√t) z) (units (√t) z i + x)
  let e : Sample ι n := fun _ x => x
  let k : Sample ι n := fun i x => g (units (√t) z i + x)
  change bracket p ((√t)⁻¹ • f) k = bracket p ((√t)⁻¹ • e) k
  rw [bracket_smul, bracket_smul]
  exact congrArg ((√t)⁻¹ * ·) (Heat.test_score p (units (√t) z) g hg)

private theorem response_noise (p : Law ι) (z : ι → Space n) (t : ℝ) :
    bracket p (noise t) (response p z t) = bracket p (response p z t) (response p z t) :=
  (response_test p z t (fun y => (√t)⁻¹ • score p (units (√t) z) y)
    (response_finite p z t)).symm

private theorem response_energy (p : Law ι) (z : ι → Space n) {t : ℝ} (ht : 0 < t) :
    bracket p (response p z t) (response p z t) = scaledFisher (√t) p z := by
  rw [scaledFisher_eq (sqrt_pos.mpr ht), ← Heat.score_energy, Finset.sum_div]
  unfold bracket
  refine sum_congr rfl fun i _ => ?_
  simp only [response, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, integral_const_mul, inv_pow]
  ring

private theorem noise_orthogonal (p : Law ι) (v : ι → Space n) (t : ℝ) :
    bracket p (noise t) (fixed v) = 0 := by
  have h : Integrable (fun x : Space n => x) γ := IsGaussian.integrable_id
  rw [bracket_comm]
  simp only [bracket, noise, fixed, real_inner_smul_right, integral_const_mul,
    integral_inner h, integral_id_stdGaussian,
    inner_zero_right, mul_zero, sum_const_zero]

private theorem noise_energy (p : Law ι) {t : ℝ} (ht : 0 < t) :
    bracket p (noise (n := n) t) (noise t) = n / t := by
  simp only [bracket, noise, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow, sq_sqrt ht.le, integral_const_mul, MarkFisher.second,
    ← sum_mul, p.total, one_mul, Space, finrank_euclideanSpace_fin]
  ring

private theorem fixed_energy (p : Law ι) (v : ι → Space n) :
    bracket p (fixed v) (fixed v) = ∑ i, p.prob i * ‖v i‖ ^ 2 := by
  simp [bracket, fixed]

namespace Model

variable (d : Model n ι κ)

private def residual (t : ℝ) : Sample (ι × κ) n :=
  fun ij => response (d.q ij.1) (d.X ij.1) t ij.2

private theorem bracket_joint (F G : Sample (ι × κ) n) :
    bracket d.joint F G =
      ∑ i, d.p.prob i * bracket (d.q i) (fun j => F (i, j)) (fun j => G (i, j)) := by
  simp only [bracket, joint, Fintype.sum_prod_type, mul_sum, mul_assoc]

private theorem residual_energy {t : ℝ} (ht : 0 < t) :
    bracket d.joint (d.residual t) (d.residual t) = d.F2 t := by
  rw [d.bracket_joint, F2]
  exact sum_congr rfl fun i _ =>
    congrArg (d.p.prob i * ·) (response_energy (d.q i) (d.X i) ht)

private theorem translation_energy :
    bracket d.joint (fixed (d.Q ∘ Prod.fst)) (fixed (d.Q ∘ Prod.fst)) = d.Q2 := by
  simp only [fixed_energy, joint, Q2, Fintype.sum_prod_type, Function.comp_apply,
    ← sum_mul, ← mul_sum, Law.total, mul_one]

/-- At fixed label every function of the translated output is a test
of the noisy residual. -/
private theorem residual_test (t : ℝ) (G : Sample (ι × κ) n) (hG : FiniteEnergy G)
    (g : ι → Space n → Space n)
    (he : ∀ i j x, G (i,j) x = g i (units (√t) (d.X i) j + x)) :
    bracket d.joint (d.residual t) G = bracket d.joint (noise t) G := by
  rw [d.bracket_joint, d.bracket_joint]
  refine sum_congr rfl fun i _ => congrArg (d.p.prob i * ·) ?_
  have hi (j : κ) : MemLp (fun x => g i (units (√t) (d.X i) j + x)) 2 γ := by
    simp_rw [← he]
    exact hG (i,j)
  have := response_test (d.q i) (d.X i) t (g i) hi
  simp_rw [← he] at this
  exact this

private theorem residual_projection (u t : ℝ) :
    bracket d.joint (d.residual t) (response d.joint (d.centers u) t) =
      bracket d.joint (response d.joint (d.centers u) t) (response d.joint (d.centers u) t) := by
  refine Eq.trans (d.residual_test t _ (response_finite _ _ _)
    (fun i y => (√t)⁻¹ • score d.joint (units (√t) (d.centers u))
      ((√t)⁻¹ • d.star u i + y)) ?_) (response_noise _ _ _)
  intro i j x
  simp only [response, units, centers, smul_add, add_assoc]

private theorem residual_orthogonal (t : ℝ) :
    bracket d.joint (d.residual t) (fixed (d.Q ∘ Prod.fst)) = 0 := by
  refine Eq.trans (d.residual_test t _ (fun i => memLp_const (d.Q i.1))
    (fun i _ => d.Q i) (fun _ _ _ => rfl)) (noise_orthogonal _ _ _)

/-- The residual score has the same pairing with the output score as
the output score itself. The resulting square is nonnegative for any
choice of coefficients, independently of the noise variance t. -/
theorem square_nonneg (u B T : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ scaledFisher (√t) d.joint (d.centers u) -
      2*(T/(B*u))*scaledFisher (√t) d.joint (d.centers u) -
      2/B*pairing d.joint (d.centers u) (d.Q ∘ Prod.fst) t +
      (T/(B*u))^2*d.F2 t + d.Q2/B^2 := by
  have hf : FiniteEnergy (d.residual t) := fun ij => response_finite _ _ _ ij.2
  have hq : FiniteEnergy (ι := ι × κ) (fixed (d.Q ∘ Prod.fst)) := fun ij => memLp_const (d.Q ij.1)
  have he := expand d.joint (T/(B*u)) B (response_finite _ _ _) hf hq
    (d.residual_projection u t) (d.residual_orthogonal t)
  rw [response_energy _ _ ht, d.residual_energy ht, d.translation_energy] at he
  refine le_trans ?_ he.le
  exact sum_nonneg fun i _ => mul_nonneg (d.joint.nonneg i)
    (integral_nonneg fun x => real_inner_self_nonneg)

/-- In the Gaussian comparison the residual score is scaled white noise.
Its energy is n/T and the same square is the integrand defining R. -/
theorem square_star_eq (u B T : ℝ) (hu : 0 < u) (hT : 0 < T) :
    d.R B u T = B*(scaledFisher (√T) d.p (d.star u) -
      2*(T/(B*u))*scaledFisher (√T) d.p (d.star u) -
      2/B*pairing d.p (d.star u) d.Q T +
      (T/(B*u))^2*((n : ℝ)/T) + d.Q2/B^2) := by
  have hf : FiniteEnergy (noise (ι := ι) (n := n) T) := fun _ =>
    (IsGaussian.memLp_two_id (μ := γ)).const_smul (√T)⁻¹
  have hq : FiniteEnergy (fixed d.Q) := fun i => memLp_const (d.Q i)
  have he := expand d.p (T/(B*u)) B (response_finite _ _ _) hf hq
    (response_noise d.p (d.star u) T) (noise_orthogonal _ _ _)
  rw [response_energy _ _ hT, noise_energy _ hT, fixed_energy] at he
  refine congrArg (B * ·) (Eq.trans ?_ he)
  have ha : T/(B*u) * (√T)⁻¹ = (B*u)⁻¹ * √T := by
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv T (√T), div_sqrt]
    ring
  have hb : (B*u)⁻¹*u = B⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
  simp only [bracket, Pi.sub_apply, Pi.smul_apply, real_inner_self_eq_norm_sq,
    response, fixed, noise, units, smul_add, smul_smul, ha, hb, sub_add_eq_sub_sub,
    sub_right_comm]

end Model

end Six.PathFlow
