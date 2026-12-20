import Six.CoarseMin
import Letters.ConditionalShift
import Letters.ProjectedShift

/-! Disclosure cost for the optimizing label at weight two. The output
information is bounded by the energy in units of the noise variance. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Letters.ShiftLaw Real Finset

variable {ι α : Type} [Fintype ι] [Fintype α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def oneClass : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private theorem noise_info (p : Law ι) (x : ι → E) :
    info p oneClass (0 : Unit → E) x 1 =
      gaussian x p.prob - entropy oneClass (0 : Unit → E) := by
  have he : pdf (mix p oneClass) (clouds (0 : Unit → E) x 1) = pdf p x := by
    funext y
    simp only [Entropy.pdf, Score.density, Fintype.sum_prod_type, Fintype.sum_unique,
      Score.component, clouds, Pi.zero_apply, zero_add, one_smul, weight, mix, oneClass, mul_one]
  rw [info, gaussian_eq]
  simp only [entropy, loss, he]

private theorem noise_lower (p : Law ι) (x : ι → E) :
    entropy oneClass (0 : Unit → E) ≤ gaussian x p.prob := by
  have h := scaledInfo_nonneg one_pos p oneClass (0 : Unit → E) x
  have hz : units 1 (0 : Unit → E) = 0 := by funext i; simp [units]
  have hx : units 1 x = x := by funext i; simp [units]
  rwa [scaledInfo_eq one_pos, hz, hx, noise_info, sub_nonneg] at h

private theorem noise_upper (p : Law ι) (x : ι → E) :
    2 * (gaussian x p.prob - entropy oneClass (0 : Unit → E)) ≤
      ∑ i, p.prob i * ‖x i‖^2 := by
  let m := ∑ i, p.prob i • x i
  have hm : ∑ i, p.prob i • (x i - m) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, p.total, one_smul, m, sub_self]
  have hi := info_quadratic_le p oneClass (0 : Unit → E) (fun i => x i - m) 1 hm
  rw [info_translate, noise_info, one_pow, one_mul] at hi
  have hv := mean_cost_le p x 0
  simp only [sub_zero] at hv
  unfold m at hi
  linarith

variable {p : Law ι}

/-- The Gaussian output reveals at most the prior energy in doubled nats. -/
theorem Split.outputInfo_le_energy (s : Split p α) (x : ι → E) :
    s.outputInfo x ≤ ∑ i, p.prob i * ‖x i‖^2 := by
  have h := sum_le_sum (s := univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (noise_lower (s.post a) x) (s.weight.nonneg a))
  rw [← sum_mul, s.weight.total, one_mul] at h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) zero_le_two).trans (noise_upper p x)

/-- A constant label has zero objective, so the maximizing label costs
at most twice its output information. -/
theorem Split.inputInfo_le_of_optimal (s : Split p α) (x : ι → E) {K : ℝ} (hK : 0 < K)
    (hs : s.Optimal (fun i => (√K)⁻¹ • x i) 2) :
    s.inputInfo ≤ 2*(∑ i, p.prob i * ‖x i‖^2)/K := by
  let t : Split p Unit := ⟨oneClass, fun _ => p, by simp [oneClass]⟩
  let y := fun i => (√K)⁻¹ • x i
  have hz : t.inputInfo = 0 := by simp [t, Split.inputInfo, oneClass]
  have hz' : t.outputInfo y = 0 := by simp [t, Split.outputInfo, oneClass]
  have h : 0 ≤ 2*s.outputInfo y - s.inputInfo := by
    have hu := hs t
    change 2*t.outputInfo y - (2-1)*t.inputInfo ≤ 2*s.outputInfo y - (2-1)*s.inputInfo at hu
    simpa [hz, hz', show (2 : ℝ)-1 = 1 by norm_num] using hu
  have hy : ∑ i, p.prob i * ‖y i‖^2 = (∑ i, p.prob i * ‖x i‖^2)/K := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, sq_sqrt hK.le]
    ring
  have hc := s.outputInfo_le_energy y
  rw [hy] at hc
  rw [mul_div_assoc]
  linarith

end Six.Label
