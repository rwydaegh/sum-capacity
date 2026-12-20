import Six.MeanCovBasic
import Six.CrossWeakScales
import Six.SyncComplement

/-! The covariance coefficient is uniform in the pilot law and the gain. -/
noncomputable section
namespace Six.MeanCov

open MeasureTheory Letters.Channel Real Comparison SyncComplement CrossWeak

variable {k : Constants} {v : Reference} {f : Frame} {z : Row} {δ : ℝ}

theorem budget_nonneg (k : Constants) (v : Reference) (f : Frame) (z : Row) :
    0 ≤ k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B) :=
  add_nonneg (mul_nonneg (mul_nonneg k.γ_pos.le (sqrt_nonneg _)) f.hu)
    (mul_nonneg (sq_nonneg _) (add_nonneg z.heB (mul_nonneg k.θ_nonneg f.hB)))

theorem combine {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m r : ℕ} {W : Ω → Space n} {U : Ω → Space m} {Y Z : Ω → Space r}
    {C : ℝ} (hv : Valid v δ)
    (hw : MemLp W 2 μ) (hu : MemLp U 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ)
    (h₁ : v.g * cross μ W Y ≤ 3*C) (h₂ : v.g * cross μ U Y ≤ 3*C)
    (h₃ : cross μ W Z ≤ 2*(z.eB + k.θ*f.B)) (h₄ : cross μ U Z = 0)
    (hc : C ≤ 8^2 * (k.γ*√v.g*f.u)) (b : Heats) :
    (√b.q)⁻¹^2 * (v.g * (cross μ W (fun ω => Y ω - dE v b • Z ω) +
      cross μ U (fun ω => Y ω - dE v b • Z ω))) ≤
        768 * (k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)) := by
  have hg := hv.hg
  have hm : 0 ≤ z.eB+k.θ*f.B := add_nonneg z.heB (mul_nonneg k.θ_nonneg f.hB)
  have he := mul_le_mul (dE_bound v b hv) h₃
    (show 0 ≤ cross μ W Z by unfold cross; positivity) (by positivity)
  have hq : 1 ≤ b.q := by
    unfold Heats.q
    linarith only [mul_le_mul_of_nonneg_left b.η_le (exp_pos 1).le,exp_one_gt_two]
  have hi : (√b.q)⁻¹^2 ≤ 1 := by
    rw [inv_pow,sq_sqrt b.q_pos.le]
    exact inv_le_one_of_one_le₀ hq
  have hZ : MemLp (fun ω => dE v b • Z ω) 2 μ := hz.const_smul (dE v b)
  have ha := split_bound hw hy hZ
  have hb := split_bound hu hy hZ
  rw [scaled_right] at ha hb
  rw [h₄,mul_zero,mul_zero,add_zero] at hb
  refine (mul_le_of_le_one_left (by unfold cross; positivity) hi).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hb) hg.le,h₁,h₂,
    mul_le_mul_of_nonneg_left he hg.le,hc,mul_nonneg (sq_nonneg v.g) hm]

theorem price {c : Base} (p : Margin c) {D : ℝ} (hC : 768*p.C ≤ k.C₁)
    (h : D ≤ 768 * (k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B))) :
    p.C * D ≤ k.C₁ * (k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)) := by
  refine (mul_le_mul_of_nonneg_left h p.C_pos.le).trans ?_
  rw [← mul_assoc,mul_comm p.C]
  exact mul_le_mul_of_nonneg_right hC (budget_nonneg k v f z)

end Six.MeanCov
