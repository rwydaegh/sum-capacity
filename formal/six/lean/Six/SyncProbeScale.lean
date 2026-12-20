import Six.SyncProbeTilt
import Six.SyncProbeFinite
import Six.SyncProbePredict

/-! Scale the auxiliary probe to variance r, apply the exponential
test to the original displacement and then use the exact chain rule
for its joint observation with the noisy receiver. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open ShiftLaw

variable (q : Law κ) (p : Law ι) (x : ι → Space n) (y : κ × ι → Space m)
    {K r : ℝ}

def units (r : ℝ) (i : ι) := (√r)⁻¹ • x i

theorem units_energy (hr : 0 < r) : energy p (units x r) = energy p x / r := by
  simp only [units,energy,avg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    sq_sqrt hr.le,inv_mul_eq_div,← mul_div_assoc,← sum_div]

set_option maxHeartbeats 450000 in
theorem units_tilt (hr : 0 < r)
    (hm : ∀ u : Space n, (∑ i, p.prob i * exp ⟪u,x i⟫) ≤ exp (K*‖u‖^2/2)) (i : ι) :
    logLaplace p (fun j => ⟪units x r i,units x r j⟫) ≤ K/(2*r^2) * ‖x i‖^2 := by
  have he (j : ι) : ⟪units x r i,units x r j⟫ = ⟪r⁻¹ • x i,x j⟫ := by
    unfold units
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,← mul_assoc,
      ← sq,inv_pow,sq_sqrt hr.le]
  simp_rw [he]
  have hh : logLaplace p (fun j => ⟪r⁻¹ • x i,x j⟫) ≤ K*‖r⁻¹ • x i‖^2/2 :=
    (Real.log_le_log (laplace_pos p (fun j => ⟪r⁻¹ • x i,x j⟫)) (hm (r⁻¹ • x i))).trans_eq
      (Real.log_exp _)
  refine hh.trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  ring

theorem divergence (hr : 0 < r)
    (hm : ∀ u : Space n, (∑ i, p.prob i * exp ⟪u,x i⟫) ≤ exp (K*‖u‖^2/2)) :
    energy p (units x r) + 2*(floorH n - gaussian (units x r) p.prob) ≤
      K/r^2 * energy p x := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (units_tilt p x hr hm i) (p.nonneg i))
  simp_rw [mul_left_comm (p.prob _) (K/(2*r^2)),← mul_sum] at h
  have hl := mixture_lower p (units x r)
  unfold floorH energy avg
  rw [show K/r^2 = 2*(K/(2*r^2)) by ring]
  linarith only [h,hl]

theorem lift_energy : energy (mix q p) (x ∘ Prod.snd) = energy p x := by
  simp only [energy,avg,Fintype.sum_prod_type,Function.comp_apply,mix,mul_assoc,
    ← mul_sum,← sum_mul,q.total,one_mul]

theorem lift_entropy : gaussian (x ∘ Prod.snd) (mix q p).prob = gaussian x p.prob := by
  rw [gaussian_eq,gaussian_eq]
  simp only [Entropy.entropy,loss,lifted_pdf]

theorem bound {A c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hm : ∀ u : Space n, (∑ i, p.prob i * exp ⟪u,x i⟫) ≤ exp (K*‖u‖^2/2))
    (h : ∀ {α : Type} [Fintype α] (l : Split p α),
      (l.leftProd q).outputInfo y ≤ A + c*l.inputInfo) :
    prediction (mix q p) (x ∘ Prod.snd) y / r ≤
      K/r^2 * energy p x + (A + c*(energy p x/r)) := by
  let u := units x r
  let v : κ × ι → Space n := u ∘ Prod.snd
  have hi : 2 * (gaussian y (mix q p).prob - given (mix q p) v y) ≤
      A + c*energy p u := affine q p u y hc h
  have hd := divergence p x hr hm
  have he : prediction (mix q p) v y = prediction (mix q p) (x ∘ Prod.snd) y / r := by
    change prediction (mix q p) (fun ij => (√r)⁻¹ • (x ∘ Prod.snd) ij) y = _
    rw [scaled_prediction,inv_pow,sq_sqrt hr.le,inv_mul_eq_div]
  have hp := predict (mix q p) v y
  have hs := swap (mix q p) v y
  have hx : energy (mix q p) v = energy p u := lift_energy q p u
  have hz : gaussian v (mix q p).prob = gaussian u p.prob := lift_entropy q p u
  have hu : energy p u = energy p x / r := units_energy p x hr
  rw [he,hx] at hp
  rw [hz] at hs
  rw [← hu]
  change energy p u + 2*(floorH n - gaussian u p.prob) ≤ _ at hd
  linarith only [hi,hd,hp,hs]

end Six.SyncProbe
