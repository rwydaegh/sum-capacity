import Six.SyncJoinChoices

/-! Sum the two contributions to the innovation pairing. The error
caused by the common noise is linear in the maximal correlation and
quadratic after the final Cauchy inequality. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset

theorem attenuated_sum {ι : Type} (S : Finset ι) (u v f q z : ι → ℝ)
    {E W M β δ D Q : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) (hM : 0 ≤ M) (hβ : 0 < β)
    (hδ : 0 ≤ δ) (hs : 200*δ + 2000*M/β ≤ D/6)
    (hp : ∑ i ∈ S, (u i)^2 * (v i)^2 ≤ 5*δ*(E+W))
    (hf : ∑ i ∈ S, (f i)^2 ≤ 4*E) (hq : ∑ i ∈ S, (q i)^2 ≤ 100*Q)
    (hz : ∀ i ∈ S, z i ≤ (u i*v i + 6*√(M/β)*f i)*q i) :
    (∑ i ∈ S, z i) ≤ √(D*(E+W)/6*(100*Q)) := by
  let a := fun i => u i*v i + 6*√(M/β)*f i
  have ht (i) : a i ^ 2 ≤ 2*((u i)^2 * (v i)^2) + 72*(M/β)*(f i)^2 := by
    have hu := sq_nonneg (u i*v i - 6*√(M/β)*f i)
    unfold a
    have he := congrArg (· * (f i)^2) (sq_sqrt (div_nonneg hM hβ.le))
    nlinarith only [hu,he]
  have hr : 0 ≤ M/β := div_nonneg hM hβ.le
  have ha : (∑ i ∈ S, a i^2) ≤ D*(E+W)/6 := by
    refine (sum_le_sum (fun i _ => ht i)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have hb : 10*δ + 288*(M/β) ≤ D/6 := by
      rw [mul_div_assoc] at hs
      linarith only [hs,hδ,hr]
    have hc := mul_le_mul_of_nonneg_right hb (add_nonneg hE hW)
    linarith only [hc,mul_le_mul_of_nonneg_left hf hr,hp,mul_nonneg hr hW]
  have h₀ := (sum_nonneg fun i (_ : i ∈ S) => sq_nonneg (a i)).trans ha
  have h₁ := (sum_nonneg fun i (_ : i ∈ S) => sq_nonneg (q i)).trans hq
  refine (sum_le_sum hz).trans ?_
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (mul_nonneg h₀ h₁)]
  exact (sum_mul_sq_le_sq_mul_sq S a q).trans
    (mul_le_mul ha hq (sum_nonneg fun i _ => sq_nonneg _) h₀)

theorem attenuated_point {x y z a b c t u : ℝ} (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : u ∈ Set.Icc (1/4:ℝ) 5)
    (hx : |x| ≤ a * c) (hy : |y| ≤ t * b * c)
    (hz : z = -u*x + (1+u)*y) :
    z ≤ (u*a + 6*t*b)*c := by
  have h₀ : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/4).trans hu.1
  have h₁ : 0 ≤ 1+u := by positivity
  have h₂ : 1+u ≤ 6 := by linarith only [hu.2]
  rw [hz]
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 h₀
  have hk := (mul_le_mul_of_nonneg_left (abs_le.mp hy).2 h₁).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))
  linarith only [hh,hk]

end Six.SyncJoin
