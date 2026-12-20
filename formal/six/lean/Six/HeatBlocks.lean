import Six.FineDiagonal

/-! Gaussian heat with a separate variance in each coordinate of a fixed
orthonormal basis. We differentiate the finite mixture in standard
coordinates and express the derivative in the original coordinates. -/

noncomputable section

namespace Six.HeatBlocks

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.ShiftLaw
open Finset Real FineRotation FineDiagonal
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (q : Law ι) (x : ι → E)
    (Q S : κ → ℝ) (k : κ)

def energy : ℝ := ∑ i, q.prob i * ⟪e k, x i⟫ ^ 2

def axis (i : ι) (z : E) := ⟪e k, score q x (x i + z)⟫

def component (i : ι) (z : E) := (√(S k))⁻¹ * axis e q (centers e x S) k i z

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- Coordinate Fisher information of the observation. -/
def F := ∑ i, q.prob i * ∫ z, component e q x S k i z ^ 2 ∂γ

/-- Entropy above standard Gaussian noise, in doubled nats. -/
def H := 2 * entropy q (centers e x S) + (∑ j, log (S j)) -
    (Module.finrank ℝ E : ℝ) * (1 + log (2 * π))

/-- The diagonal Gaussian reference formula, with reference variances Q + S. -/
def D := (∑ j, (log (Q j + S j) + (energy e q x j + S j) / (Q j + S j) - 1)) - H e q x S

theorem axis_lp (i : ι) : MemLp (axis e q x k i) 2 γ :=
  (Heat.S_lp q x i).continuousLinearMap_comp (innerSL ℝ (e k))

theorem component_lp (i : ι) : MemLp (component e q x S k i) 2 γ :=
  (axis_lp e q (centers e x S) k i).const_smul (√(S k))⁻¹

theorem noise_lp : MemLp (fun z => ⟪e k, z⟫) 2 γ :=
  (IsGaussian.memLp_two_id (μ := γ)).continuousLinearMap_comp (innerSL ℝ (e k))

theorem noise_mean : (∫ z, ⟪e k, z⟫ ∂γ) = 0 := by
  have hi : Integrable (fun z : E => z) γ := IsGaussian.integrable_id
  rw [integral_inner hi, integral_id_stdGaussian, inner_zero_right]

theorem noise_second : (∫ z, ⟪e k, z⟫ ^ 2 ∂γ) = 1 := by
  have hu := variance_dual_stdGaussian (innerSL ℝ (e k))
  rw [variance_eq_integral (innerSL ℝ (e k)).continuous.aemeasurable,
    integral_strongDual_stdGaussian, innerSL_apply_norm, e.norm_eq_one, one_pow] at hu
  simpa only [sub_zero, innerSL_apply_apply] using hu

/-- Regression of a single standardized coordinate. -/
theorem test_axis (g : E → E) (hg : ∀ i, MemLp (fun z => g (x i + z)) 2 γ) :
    (∑ i, q.prob i * ∫ z, axis e q x k i z * ⟪e k, g (x i + z)⟫ ∂γ) =
      ∑ i, q.prob i * ∫ z, ⟪e k, z⟫ * ⟪e k, g (x i + z)⟫ ∂γ := by
  have ht := Heat.test_score q x (fun y => proj e k (g y))
    (fun i => (hg i).continuousLinearMap_comp (proj e k))
  have he (v w : E) : ⟪v, proj e k w⟫ = ⟪e k, v⟫ * ⟪e k, w⟫ := by
    rw [proj_eq, real_inner_smul_right, real_inner_comm (e k) v, mul_comm]
  simpa only [he, axis] using ht

theorem noise_axis :
    (∑ i, q.prob i * ∫ z, axis e q x k i z * ⟪e k, z⟫ ∂γ) =
      ∑ i, q.prob i * ∫ z, axis e q x k i z ^ 2 ∂γ := by
  have he := test_axis e q x k (score q x) (Heat.S_lp q x)
  simp only [axis, ← sq, mul_comm ⟪e k, _⟫ ⟪e k, score _ _ _⟫] at he ⊢
  exact he.symm

theorem axis_observation :
    (∑ i, q.prob i * ∫ z, axis e q x k i z * ⟪e k, x i + z⟫ ∂γ) = 1 := by
  rw [test_axis e q x k (fun y => y) (fun i => (memLp_const (x i)).add IsGaussian.memLp_two_id)]
  have he (y : E) : (∫ z, ⟪e k, z⟫ * ⟪e k, y + z⟫ ∂γ) = 1 := by
    simp only [inner_add_right, mul_add, ← sq]
    have hn := noise_lp e k
    rw [integral_add ((hn.integrable (by simp)).mul_const _) hn.integrable_sq,
      integral_mul_const, noise_mean, zero_mul, zero_add, noise_second]
  simp_rw [he, mul_one, q.total]

theorem axis_center :
    (∑ i, q.prob i * ∫ z, axis e q x k i z * ⟪e k, x i⟫ ∂γ) =
      1 - ∑ i, q.prob i * ∫ z, axis e q x k i z ^ 2 ∂γ := by
  rw [← noise_axis, eq_sub_iff_add_eq, ← sum_add_distrib, ← axis_observation e q x k]
  refine sum_congr rfl fun i _ => ?_
  have hi := axis_lp e q x k i
  have hpair : Integrable (fun z => axis e q x k i z * ⟪e k, z⟫) γ := hi.integrable_mul (noise_lp e k)
  rw [← mul_add, ← integral_add ((hi.integrable (by simp)).mul_const _)
    hpair]
  simp only [inner_add_right, mul_add]

theorem observation_second :
    (∑ i, q.prob i * ∫ z, ⟪e k, x i + z⟫ ^ 2 ∂γ) = energy e q x k + 1 := by
  have he (y : E) : (∫ z, ⟪e k, y + z⟫ ^ 2 ∂γ) = ⟪e k, y⟫ ^ 2 + 1 := by
    have hn := noise_lp e k
    simp only [inner_add_right, add_sq]
    have hi := (hn.integrable (by simp)).const_mul (2 * ⟪e k, y⟫)
    rw [integral_add ((integrable_const _).fun_add hi) hn.integrable_sq,
      integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_const_mul, noise_mean, mul_zero, add_zero, noise_second]
  simp only [he, mul_add, sum_add_distrib, mul_one, q.total, energy]

private theorem difference_energy (a b : ℝ) :
    (∑ i, q.prob i * ∫ z, (a * axis e q x k i z - b * ⟪e k, x i + z⟫) ^ 2 ∂γ) =
      a ^ 2 * (∑ i, q.prob i * ∫ z, axis e q x k i z ^ 2 ∂γ) -
        2 * a * b + b ^ 2 * (energy e q x k + 1) := by
  have he (v w : ℝ) : (a * v - b * w)^2 =
      a^2 * v^2 - 2*a*b * (v*w) + b^2 * w^2 := by ring
  rw [← observation_second, ← mul_one (2*a*b), ← axis_observation e q x k,
    mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ha := axis_lp e q x k i
  have hb : MemLp (fun z => ⟪e k, x i + z⟫) 2 γ :=
    ((memLp_const (x i)).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp
      (innerSL ℝ (e k))
  have h₁ := ha.integrable_sq.const_mul (a^2)
  have h₂ : Integrable (fun z => 2*a*b * (axis e q x k i z * ⟪e k, x i + z⟫)) γ :=
    (ha.integrable_mul hb).const_mul (2*a*b)
  have h₃ := hb.integrable_sq.const_mul (b^2)
  have h₁₂ : Integrable (fun z => a^2 * axis e q x k i z ^ 2 -
      2*a*b * (axis e q x k i z * ⟪e k, x i + z⟫)) γ := h₁.sub h₂
  simp_rw [he]
  rw [integral_add h₁₂ h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul]
  ring

omit [BorelSpace E] in
theorem F_eq (hs : 0 < S k) :
    F e q x S k = (∑ i, q.prob i * ∫ z, axis e q (centers e x S) k i z ^ 2 ∂γ) / S k := by
  simp only [F, component, mul_pow, inv_pow, sq_sqrt hs.le, integral_const_mul,
    mul_left_comm (q.prob _) (S k)⁻¹, ← mul_sum, div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem energy_centers (hs : 0 < S k) :
    energy e q (centers e x S) k = energy e q x k / S k := by
  simp only [energy, centers, diag_inner, mul_pow, inv_pow, sq_sqrt hs.le,
    mul_left_comm (q.prob _) (S k)⁻¹, ← mul_sum, div_eq_inv_mul]

/-- Expanding the relative score gives the ordinary Fisher information
and the exact second moment correction. -/
theorem J_eq (hs : 0 < S k) (hQ : 0 < Q k + S k) :
    J e q x Q S k = F e q x S k - 2 / (Q k + S k) +
      (energy e q x k + S k) / (Q k + S k)^2 := by
  have hr := sqrt_pos.mpr hs
  have he (i : ι) (z : E) : relative e q x Q S k i z =
      (√(S k))⁻¹ * axis e q (centers e x S) k i z -
        ((Q k + S k)⁻¹ * √(S k)) * ⟪e k, centers e x S i + z⟫ := by
    simp only [relative, axis, centers, inner_add_right, diag_inner]
    field_simp
  unfold J
  simp_rw [he]
  rw [difference_energy, energy_centers e q x S k hs, F_eq e q x S k hs,
    mul_pow, inv_pow, sq_sqrt hs.le]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diag_sum (v : κ → ℝ) (y : E) :
    diag e v y = ∑ j, v j • proj e j y := by
  simp only [FineRotation.diag, _root_.sum_apply, _root_.smul_apply, proj]

/-- Pair the ordinary standardized score with a velocity of the centers. -/
def pairing (v : ι → E) := ∑ i, q.prob i * ∫ z,
  ⟪score q x (x i + z), v i⟫ ∂γ

theorem pairing_diag (a : κ → ℝ) :
    pairing q x (fun i => diag e a (x i)) =
      ∑ j, a j * (1 - ∑ i, q.prob i * ∫ z, axis e q x j i z ^ 2 ∂γ) := by
  have he (i : ι) (z : E) : ⟪score q x (x i + z), diag e a (x i)⟫ =
      ∑ j, a j * (axis e q x j i z * ⟪e j, x i⟫) := by
    rw [diag_sum, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, proj_eq, real_inner_smul_right,
      real_inner_comm (e j) (score _ _ _), mul_comm ⟪e j, x i⟫]
    rfl
  have hi (i : ι) (j : κ) : Integrable (fun z =>
      a j * (axis e q x j i z * ⟪e j, x i⟫)) γ :=
    (((axis_lp e q x j i).integrable (by simp)).mul_const _).const_mul _
  unfold pairing
  simp_rw [he, integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← axis_center, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

section Curves

variable {T : ℝ → κ → ℝ} {d : κ → ℝ} {u : ℝ}

private theorem invSqrt_derivative {s : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivAt s a u) (hs : 0 < s u) :
    HasDerivAt (fun v => (√(s v))⁻¹) (-a / (2 * s u) * (√(s u))⁻¹) u := by
  have hr := sqrt_pos.mpr hs
  have hu := (hasDerivAt_inv hr.ne').comp u ((Real.hasDerivAt_sqrt hs.ne').comp u hd)
  refine hu.congr_deriv ?_
  field_simp
  rw [sq_sqrt hs.le]
  ring

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centers_derivative {y : ℝ → ι → E} {h : ι → E}
    (hy : HasDerivAt y h u) (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => centers e (y v) (T v))
      (fun i => diag e (fun j => -d j / (2*T u j)) (centers e (y u) (T u) i) +
        centers e h (T u) i) u := by
  apply hasDerivAt_pi.mpr
  intro i
  have hp (j : κ) : HasDerivAt (fun v => proj e j (y v i)) (proj e j (h i)) u :=
    (proj e j).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mp hy i)
  rw [diag_sum, show centers e h (T u) i = ∑ j, (√(T u j))⁻¹ • proj e j (h i) from
    diag_sum _ _ _, ← sum_add_distrib]
  simp only [centers, proj_diag, smul_smul]
  simp_rw [diag_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact ((invSqrt_derivative (hd j) (hs j)).smul (hp j)).congr_deriv (add_comm _ _)

theorem pairing_add (a b : ι → E) :
    pairing q x (fun i => a i + b i) = pairing q x a + pairing q x b := by
  unfold pairing
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [inner_add_right]
  rw [integral_add (Heat.pair_int (Heat.S_lp q x i) (memLp_const (a i)))
    (Heat.pair_int (Heat.S_lp q x i) (memLp_const (b i))), mul_add]

/-- Joint variation of centers and diagonal noise. The center velocity
is paired with the score in coordinates standardized by the noise. -/
theorem H_path {y : ℝ → ι → E} {h : ι → E}
    (hy : HasDerivAt y h u) (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => H e q (y v) (T v))
      ((∑ j, d j * F e q (y u) (T u) j) +
        2 * pairing q (centers e (y u) (T u)) (centers e h (T u))) u := by
  have hc := centers_derivative e hy hd hs
  have hl : HasDerivAt (fun v => ∑ j, log (T v j)) (∑ j, d j / T u j) u :=
    HasDerivAt.fun_sum fun j _ => (hd j).log (hs j).ne'
  have he := (((Heat.entropy_path q hc).const_mul 2).add hl).sub_const
    ((Module.finrank ℝ E : ℝ) * (1 + log (2 * π)))
  refine he.congr_deriv ?_
  change 2 * pairing q (centers e (y u) (T u))
    (fun i => diag e (fun j => -d j / (2*T u j)) (centers e (y u) (T u) i) +
      centers e h (T u) i) + _ = _
  rw [pairing_add, pairing_diag, mul_add, add_right_comm, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [F_eq e q (y u) (T u) j (hs j)]
  have hp := hs j
  field_simp
  ring

theorem H_derivative (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => H e q x (T v)) (∑ j, d j * F e q x (T u) j) u := by
  have he := H_path e q (hasDerivAt_const u x) hd hs
  simpa only [pairing, centers, Pi.zero_apply, map_zero, inner_zero_right,
    integral_zero, mul_zero, sum_const_zero, add_zero] using he

/-- With a fixed input and reference offset, the rate of decrease in
divergence is the sum of heat rates times coordinate relative Fisher
information. The offsets may have either sign. -/
theorem D_derivative (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) (hQ : ∀ j, 0 < Q j + T u j) :
    HasDerivAt (fun v => D e q x Q (T v))
      (-(∑ j, d j * J e q x Q (T u) j)) u := by
  let G (j : κ) (v : ℝ) :=
    log (Q j + T v j) + (energy e q x j + T v j) / (Q j + T v j) - 1
  have hg (j : κ) : HasDerivAt (G j)
      (d j * F e q x (T u) j - d j * J e q x Q (T u) j) u := by
    have hc := (hd j).const_add (Q j)
    have ha := ((hc.log (hQ j).ne').add
      (((hd j).const_add (energy e q x j)).fun_div hc (hQ j).ne')).sub_const 1
    refine ha.congr_deriv ?_
    rw [J_eq e q x Q (T u) j (hs j) (hQ j)]
    have hp := hQ j
    field_simp
    ring
  have hh : HasDerivAt (fun v => ∑ j, G j v)
      (∑ j, (d j * F e q x (T u) j - d j * J e q x Q (T u) j)) u :=
    HasDerivAt.fun_sum fun j _ => hg j
  refine (hh.sub (H_derivative e q x hd hs)).congr_deriv ?_
  rw [sum_sub_distrib]
  ring

theorem pairing_coordinates (h : ι → E) :
    pairing q (centers e x S) (centers e h S) =
      ∑ j, ∑ i, q.prob i * ∫ z, component e q x S j i z * ⟪e j, h i⟫ ∂γ := by
  have he (i : ι) (z : E) :
      ⟪score q (centers e x S) (centers e x S i + z), centers e h S i⟫ =
        ∑ j, component e q x S j i z * ⟪e j, h i⟫ := by
    change ⟪_, diag e (fun j => (√(S j))⁻¹) (h i)⟫ = _
    rw [diag_sum, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, proj_eq, real_inner_smul_right,
      real_inner_comm (e j) (score _ _ _), component, axis]
    ring
  have hi (i : ι) (j : κ) : Integrable (fun z =>
      component e q x S j i z * ⟪e j, h i⟫) γ :=
    ((component_lp e q x S j i).integrable (by simp)).mul_const _
  unfold pairing
  simp_rw [he, integral_finsetSum _ (fun j _ => hi _ j), mul_sum]
  exact sum_comm

/-- Component form of the entropy derivative, with the velocity and the
score both in the original coordinates. -/
theorem H_path_coordinates {y : ℝ → ι → E} {h : ι → E}
    (hy : HasDerivAt y h u) (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => H e q (y v) (T v))
      (∑ j, (d j * F e q (y u) (T u) j + 2 * ∑ i, q.prob i * ∫ z,
        component e q (y u) (T u) j i z * ⟪e j, h i⟫ ∂γ)) u := by
  rw [sum_add_distrib, ← mul_sum, ← pairing_coordinates]
  exact H_path e q hy hd hs

end Curves

section Constant

variable {p t : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem energy_sum :
    ∑ j, energy e q x j = ∑ i, q.prob i * ‖x i‖ ^ 2 := by
  unfold energy
  rw [sum_comm]
  simp only [← mul_sum, e.sum_sq_inner_right]

theorem H_isotropic (ht : 0 < t) :
    H e q x (fun _ => t) = Heat.H q x t := by
  have he : centers e x (fun _ => t) = units (√t) x := by
    funext i
    exact diag_const e (√t)⁻¹ (x i)
  rw [H, he, sum_const, card_univ, nsmul_eq_mul, ← Module.finrank_eq_card_basis e.toBasis,
    Heat.H, scaledEntropy_eq (sqrt_pos.mpr ht), log_sqrt ht.le]
  ring

theorem D_isotropic (p : ℝ) (ht : 0 < t) :
    D e q x (fun _ => p) (fun _ => t) = Heat.D q x t (p + t) := by
  rw [D, H_isotropic e q x ht, sum_sub_distrib, sum_add_distrib, ← sum_div,
    sum_add_distrib, energy_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Module.finrank_eq_card_basis e.toBasis,
    mul_one, Heat.D, Heat.moment]

theorem F_sum (ht : 0 < t) :
    ∑ j, F e q x (fun _ => t) j = scaledFisher (√t) q x := by
  have he := H_derivative e q x (T := fun v _ => v) (d := fun _ => 1)
    (fun _ => hasDerivAt_id' t) (fun _ => ht)
  simp only [one_mul] at he
  refine he.unique ((Heat.H_derivative q x ht).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds ht] with v hv using H_isotropic e q x hv

theorem J_sum (ht : 0 < t) (hp : 0 < p + t) :
    ∑ j, J e q x (fun _ => p) (fun _ => t) j = Heat.J q x t (p + t) := by
  have he := D_derivative e q x (fun _ => p) (T := fun v _ => v) (d := fun _ => 1)
    (fun _ => hasDerivAt_id' t) (fun _ => ht) (fun _ => hp)
  simp only [one_mul] at he
  refine neg_injective (he.unique ((Heat.D_derivative q x ht hp).congr_of_eventuallyEq ?_))
  filter_upwards [lt_mem_nhds ht] with v hv using D_isotropic e q x p hv

end Constant

section Conditional

variable {α : Type*} [Fintype α] (w : Law α) (r : α → Law ι) (y : α → ι → E)
    {T : ℝ → κ → ℝ} {d : κ → ℝ} {u : ℝ}

private theorem average_rates (f : α → κ → ℝ) (v : κ → ℝ) :
    (∑ i, w.prob i * ∑ j, v j * f i j) = ∑ j, v j * ∑ i, w.prob i * f i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Average first over the classes, then sum the individual coordinate
rates. No centering constraint is imposed within a class. -/
theorem average_D_derivative (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) (hQ : ∀ j, 0 < Q j + T u j) :
    HasDerivAt (fun v => ∑ i, w.prob i * D e (r i) (y i) Q (T v))
      (-(∑ j, d j * ∑ i, w.prob i * J e (r i) (y i) Q (T u) j)) u := by
  rw [← average_rates w (fun i j => J e (r i) (y i) Q (T u) j) d]
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [← mul_neg]
  exact (D_derivative e (r i) (y i) Q hd hs hQ).const_mul _

theorem average_H_derivative (hd : ∀ j, HasDerivAt (fun v => T v j) (d j) u)
    (hs : ∀ j, 0 < T u j) :
    HasDerivAt (fun v => ∑ i, w.prob i * H e (r i) (y i) (T v))
      (∑ j, d j * ∑ i, w.prob i * F e (r i) (y i) (T u) j) u := by
  rw [← average_rates w (fun i j => F e (r i) (y i) (T u) j) d]
  exact HasDerivAt.fun_sum fun i _ => (H_derivative e (r i) (y i) hd hs).const_mul _

end Conditional

end Six.HeatBlocks
