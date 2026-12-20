import Six.SyncJoinConditioning

/-! Average the opposite estimate over its input with the original
noise held fixed. This function is centered and has energy at most
the energy of the statistic it estimates. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  MMSE Real Finset Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ} (p : Law ι) (u : ι → Space n)
  (f : ι → ℝ)
local notation "γ" => stdGaussian (Space n)

def averaged := Block.mean p (fit p u f)

theorem weighted_datum (hz : ∑ i, p.prob i * f i = 0) :
    Block.mean p (fun i => datum n (f i)) = 0 := by
  apply Lp.ext
  have he (i) : ⇑(p.prob i • datum n (f i)) =ᵐ[γ]
      (fun _ => p.prob i * f i) := by
    filter_upwards [Lp.coeFn_smul (p.prob i) (datum n (f i)),datum_ae n (f i)]
      with z h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]
  have hm := (Lp.coeFn_finsetSum univ (fun i => p.prob i • datum n (f i))).trans
    (eventuallyEq_sum fun i _ => he i)
  filter_upwards [hm,Lp.coeFn_zero (ℝ) 2 γ] with z h₁ h₂
  rw [Block.mean,h₁,h₂,Finset.sum_apply,hz,Pi.zero_apply]

theorem averaged_zero (hz : ∑ i, p.prob i * f i = 0) :
    (∫ z, averaged p u f z ∂γ) = 0 := by
  have hh := regression p u f (fun _ => datum n 1) (fun _ => 1) (fun _ => datum_ae n 1)
  have he := congrArg (fun x : Noise n => ⟪x,datum n 1⟫) (weighted_datum (n := n) p f hz)
  simp only [Block.mean,sum_inner,real_inner_smul_left,inner_zero_left] at he
  simp only [miss,inner_sub_left,mul_sub,sum_sub_distrib,he,zero_sub,neg_eq_zero] at hh
  have hu : ⟪averaged p u f,datum n 1⟫ = 0 := by
    simpa only [averaged,Block.mean,sum_inner,real_inner_smul_left] using hh
  rw [noise_inner (Filter.EventuallyEq.rfl) (datum_ae n 1)] at hu
  simpa only [mul_one] using hu

theorem averaged_bound :
    ‖averaged p u f‖^2 ≤ ∑ i, p.prob i * (f i)^2 := by
  let y := fit p u f
  let m := Block.mean p y
  have hh : 0 ≤ ∑ i, p.prob i * ‖y i - m‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)
  have he : (∑ i, p.prob i * ⟪y i,m⟫) = ‖m‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs =>
      lhs
      unfold m Block.mean
    rw [sum_inner]
    simp only [real_inner_smul_left]
  simp only [norm_sub_sq_real,mul_sub,mul_add,mul_left_comm (p.prob _) (2:ℝ),
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,he,p.total] at hh
  have ha := regression p u f y (estimate p u f) (fit_ae p u f)
  change ∑ i, p.prob i * ⟪datum n (f i) - y i,y i⟫ = 0 at ha
  simp only [inner_sub_left,real_inner_self_eq_norm_sq,mul_sub,sum_sub_distrib] at ha
  have hb : 0 ≤ ∑ i, p.prob i * ‖datum n (f i) - y i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)
  simp only [norm_sub_sq_real,datum_norm,mul_sub,mul_add,mul_left_comm (p.prob _) (2:ℝ),
    sum_add_distrib,sum_sub_distrib,← mul_sum] at hb
  change ‖m‖^2 ≤ _
  linarith only [hh,ha,hb]

theorem centered_response (hz : ∑ i, p.prob i * f i = 0) (v : Noise n) (s : ℝ)
    (y : ι → Noise n) (hy : ∀ i, y i = datum n (f i) + v - (1+s) • fit p u f i) (i) :
    y i - Block.mean p y = datum n (f i) - (1+s) • fit p u f i + (1+s) • averaged p u f := by
  have he : Block.mean p y = v - (1+s) • averaged p u f := by
    simp only [Block.mean,hy,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib,
      ← sum_smul,p.total,one_smul,smul_comm (p.prob _) (1+s),← Finset.smul_sum]
    rw [show (∑ i, p.prob i • datum n (f i)) = 0 from weighted_datum p f hz,zero_add]
    rfl
  rw [he,hy]
  abel

end Six.SyncJoin
