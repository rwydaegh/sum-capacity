import Six.SyncJoinCov

/-! A strict covariance bound on the high input persists under
quantization, even with no positive lower bound on atom weights. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync Filter Finset
open scoped Topology RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n m : ℕ} {u : Fin m → ℝ} {M N : Fin m → Fin m → ℝ}

def form (M : Fin m → Fin m → ℝ) (u : Fin m → ℝ) :=
  ∑ i, ∑ j, u i * u j * M i j

def error (M N : Fin m → Fin m → ℝ) :=
  ∑ i, ∑ j, |M i j-N i j|

theorem form_error (M N : Fin m → Fin m → ℝ) (u : Fin m → ℝ) :
    form M u - form N u ≤ error M N * ∑ i, u i^2 := by
  let S := ∑ i, u i^2
  have hu (i : Fin m) : u i^2 ≤ S :=
    single_le_sum (f := fun a => u a^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  unfold form error
  rw [← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h : |u i * u j| ≤ S := by
    refine abs_le.mpr ⟨?_,?_⟩
    · nlinarith only [hu i, hu j, sq_nonneg (u i+u j)]
    · nlinarith only [hu i, hu j, sq_nonneg (u i-u j)]
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def highMatrix (μ : Measure Ω) (Z : Ω → Space (n+m)) (i j : Fin m) :=
  ∫ ω, Z ω (Fin.natAdd n i) * Z ω (Fin.natAdd n j) ∂μ

theorem finite_form (x : Sample μ (n+m)) (u : Fin m → ℝ) :
    form (highMatrix (n := n) (m := m) μ x.draw) u =
      ∑ a, x.word.p.prob a * (∑ j, u j * ⟪axes m j, Setup.right (n := n) (m := m) x.word a⟫)^2 := by
  have hm (i j : Fin m) : highMatrix (n := n) (m := m) μ x.draw i j =
      ∑ a, x.word.p.prob a *
        (x.word.X a (Fin.natAdd n i) * x.word.X a (Fin.natAdd n j)) := by
    have he := x.law.hasLaw.integral_comp (measurable_of_finite
      (fun a => x.word.X a (Fin.natAdd n i) * x.word.X a (Fin.natAdd n j))).aestronglyMeasurable
    rw [Entropy.Law.integral_dist] at he
    exact he
  simp only [form, hm, axes, EuclideanSpace.basisFun_inner, sq, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun a i =>
    ∑ j, x.word.p.prob a * (u j * Setup.right (n := n) (m := m) x.word a j *
      (u i * Setup.right (n := n) (m := m) x.word a i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  change u i*u j*(x.word.p.prob a*(x.word.X a (Fin.natAdd n i)*x.word.X a (Fin.natAdd n j))) =
    x.word.p.prob a*(u j*x.word.X a (Fin.natAdd n j)*(u i*x.word.X a (Fin.natAdd n i)))
  ring

theorem cov_window {Z : Ω → Space (n+m)} {V : ℕ → Sample μ (n+m)}
    (hz : Approx μ Z (fun t => (V t).draw)) {K K₀ : ℝ} (hk : K < K₀)
    (hc : ∀ u, form (highMatrix (n := n) (m := m) μ Z) u ≤ K * ∑ i, u i^2) :
    ∀ᶠ t in atTop, SyncGradient.CovLe (axes m) (V t).word.p
      (Setup.right (n := n) (m := m) (V t).word) univ K₀ := by
  let M := highMatrix (n := n) (m := m) μ Z
  let N := fun t => highMatrix (n := n) (m := m) μ (V t).draw
  have hm (i j : Fin m) : Tendsto (fun t => N t i j) atTop (𝓝 (M i j)) :=
    (hz.linear (EuclideanSpace.proj (Fin.natAdd n i))).product
      (hz.linear (EuclideanSpace.proj (Fin.natAdd n j)))
  have he : Tendsto (fun t => error (N t) M) atTop (𝓝 (error M M)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hm i j).sub_const _).abs
  have he' : error M M = 0 := by simp [error]
  rw [he'] at he
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hk))] with t ht
  intro u
  rw [← finite_form (V t)]
  have hs : error (N t) M ≤ K₀-K := le_of_lt ht
  have ha := mul_le_mul_of_nonneg_right hs (show 0 ≤ ∑ i, u i^2 from sum_nonneg fun i _ => sq_nonneg (u i))
  have hb : form M u ≤ K * ∑ i, u i^2 := hc u
  change form (N t) u ≤ _
  linarith only [ha,hb,form_error (N t) M u]

end Six.SyncJoin
