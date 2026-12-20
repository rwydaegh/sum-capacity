import Six.SyncJoinWindow

/-! Strict form inequalities for the low and high inputs pass to
all sufficiently fine finite approximations. The test vectors may
depend on the approximation index and the disclosure label. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync Filter Finset
open scoped Topology RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n m k : ℕ}

def matrix (μ : Measure Ω) (Z : Ω → Space k) (f : Fin m → Fin k) (i j : Fin m) :=
  ∫ ω, Z ω (f i) * Z ω (f j) ∂μ

theorem form_ident (x : Sample μ k) (f : Fin m → Fin k) (u : Fin m → ℝ) :
    form (matrix μ x.draw f) u =
      ∑ a, x.word.p.prob a * (∑ j, u j * x.word.X a (f j))^2 := by
  have hm (i j : Fin m) : matrix μ x.draw f i j =
      ∑ a, x.word.p.prob a * (x.word.X a (f i) * x.word.X a (f j)) := by
    have he := x.law.hasLaw.integral_comp (measurable_of_finite
      (fun a => x.word.X a (f i) * x.word.X a (f j))).aestronglyMeasurable
    rw [Entropy.Law.integral_dist] at he
    exact he
  simp only [form, hm, sq, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun a i =>
    ∑ j, x.word.p.prob a * (u j * x.word.X a (f j) * (u i * x.word.X a (f i))))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring

variable {Z : Ω → Space k} {V : ℕ → Sample μ k} (f : Fin m → Fin k)

theorem form_limits (hz : Approx μ Z (fun t => (V t).draw)) :
    Tendsto (fun t => matrix μ (V t).draw f) atTop (𝓝 (matrix μ Z f)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact (hz.linear (EuclideanSpace.proj (f i))).product
      (hz.linear (EuclideanSpace.proj (f j)))

theorem form_converges {A B : Fin m → Fin m → ℝ} {M N : ℕ → Fin m → Fin m → ℝ}
    (hM : Tendsto M atTop (𝓝 A)) (hN : Tendsto N atTop (𝓝 B)) (h : A = B) :
    Tendsto (fun t => error (M t) (N t)) atTop (𝓝 0) := by
  subst B
  have he : error A A = 0 := by simp [error]
  rw [← he]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) j).sub
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN i) j)).abs

theorem upper_window (hz : Approx μ Z (fun t => (V t).draw)) {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hc : ∀ u, form (matrix μ Z f) u ≤ ρ * ∑ i, u i^2) :
    ∀ᶠ t in atTop, ∀ u : Fin m → ℝ,
      (∑ a, (V t).word.p.prob a * (∑ j, u j * (V t).word.X a (f j))^2) ≤ ρ' * ∑ i, u i^2 := by
  have he := form_converges (form_limits f hz) tendsto_const_nhds rfl
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hρ))] with t ht u
  rw [← form_ident (V t) f u]
  have hs : error (matrix μ (V t).draw f) (matrix μ Z f) ≤ ρ'-ρ := le_of_lt ht
  have ha := mul_le_mul_of_nonneg_right hs (show 0 ≤ ∑ i, u i^2 from sum_nonneg fun i _ => sq_nonneg (u i))
  linarith only [ha,hc u,form_error (matrix μ (V t).draw f) (matrix μ Z f) u]

theorem lower_window (hz : Approx μ Z (fun t => (V t).draw)) {ρ ρ' : ℝ} (hρ : ρ' < ρ)
    (hc : ∀ u, ρ * ∑ i, u i^2 ≤ form (matrix μ Z f) u) :
    ∀ᶠ t in atTop, ∀ u : Fin m → ℝ, ρ' * ∑ i, u i^2 ≤
      ∑ a, (V t).word.p.prob a * (∑ j, u j * (V t).word.X a (f j))^2 := by
  have he := form_converges tendsto_const_nhds (form_limits f hz) rfl
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hρ))] with t ht u
  rw [← form_ident (V t) f u]
  have hs : error (matrix μ Z f) (matrix μ (V t).draw f) ≤ ρ-ρ' := le_of_lt ht
  have ha := mul_le_mul_of_nonneg_right hs (show 0 ≤ ∑ i, u i^2 from sum_nonneg fun i _ => sq_nonneg (u i))
  linarith only [ha,hc u,form_error (matrix μ Z f) (matrix μ (V t).draw f) u]

end Six.SyncJoin
