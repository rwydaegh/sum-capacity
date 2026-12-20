import Six.SplitInfo
import Six.NoisyShift
import Six.CoarseCost

/-! Conditional Gaussian replacement for independent words. We transport
the interfering signal after conditioning on its coarser label. Its
divergence can increase by at most the loss in prediction energy divided
by the reference variance, by data processing for the clean observation. -/

noncomputable section
namespace Six.Label.Split

open Letters.Entropy Finset
open scoped RealInnerProductSpace
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Law ι}

private theorem mix_expect (v : Split p β) (f : ι → ℝ) :
    (∑ b, v.weight.prob b * ∑ i, (v.post b).prob i * f i) =
      ∑ i, p.prob i * f i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, v.mix]

/-- Draw a new label using only the old label. The posterior laws
are mixtures of the old posteriors, even for zero-weight classes. -/
def coarsen (s : Split p α) (v : Split s.weight β) : Split p β where
  weight := v.weight
  post b :=
    { prob := fun i => ∑ u, (v.post b).prob u * (s.post u).prob i
      nonneg := fun i => Finset.sum_nonneg fun u _ =>
        mul_nonneg ((v.post b).nonneg u) ((s.post u).nonneg i)
      total := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, Law.total, mul_one] }
  mix i := (mix_expect v (fun u => (s.post u).prob i)).trans (s.mix i)

private theorem mean_cost (p : Law ι) (x : ι → E) (z : E) :
    (∑ i, p.prob i * ‖x i - z‖^2) =
      (∑ i, p.prob i * ‖x i - ∑ j, p.prob j • x j‖^2) +
      ‖(∑ j, p.prob j • x j) - z‖^2 := by
  let m := ∑ j, p.prob j • x j
  have cent : ∑ i, p.prob i • (x i - m) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, p.total, one_smul, m, sub_self]
  have h (i : ι) : ‖x i - z‖^2 =
      ‖x i - m‖^2 - 2*⟪x i - m, z - m⟫ + ‖m - z‖^2 := by
    rw [norm_sub_rev m z, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have inner0 : ∑ i, p.prob i * ⟪x i - m, z - m⟫ = 0 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, cent, inner_zero_left]
  simp_rw [h]
  simp only [mul_add, mul_sub, mul_left_comm (p.prob _) 2, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, inner0, ← sum_mul, p.total, one_mul, mul_zero, sub_zero]
  rfl

theorem coarsen_mean (s : Split p α) (v : Split s.weight β) (x : ι → E) (b : β) :
    classMean (s.coarsen v) x b = classMean v (classMean s x) b := by
  simp only [classMean, coarsen, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

/-- Law of total variance for two nested finite labels. -/
theorem coarsen_spread (s : Split p α) (v : Split s.weight β) (x : ι → E) :
    spread (s.coarsen v) x = spread s x + spread v (classMean s x) := by
  have h (b : β) :
      (∑ i, ((s.coarsen v).post b).prob i * ‖x i - classMean (s.coarsen v) x b‖^2) =
        (∑ a, (v.post b).prob a * ∑ i, (s.post a).prob i * ‖x i - classMean s x a‖^2) +
        ∑ a, (v.post b).prob a * ‖classMean s x a - classMean v (classMean s x) b‖^2 := by
    rw [s.coarsen_mean v x b]
    simp only [coarsen, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, mean_cost (s.post _) x (classMean v (classMean s x) b),
      mul_add, sum_add_distrib]
    rfl
  unfold spread
  simp_rw [h]
  change (∑ b, v.weight.prob b * _) = _
  rw [← mix_expect v (fun a => ∑ i, (s.post a).prob i * ‖x i - classMean s x a‖^2)]
  simp only [mul_add, sum_add_distrib]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Reversing the second draw within a coarse class gives a splitting
of the new posterior into the original fine posteriors. -/
def withinCoarse (s : Split p α) (t : Split p β) (v : Split s.weight β)
    (hm : ∀ b i, (t.post b).prob i = ∑ u, (v.post b).prob u * (s.post u).prob i)
    (b : β) : Split (t.post b) α where
  weight := v.post b
  post := s.post
  mix i := (hm b i).symm

/-- The information lost by retaining only the new label is the
information in the old label within each new class, averaged over
the classes. The two labels need not have the same alphabet. -/
theorem coarse_outputInfo (s : Split p α) (t : Split p β) (v : Split s.weight β)
    (x : ι → E) (hw : t.weight = v.weight)
    (hm : ∀ b i, (t.post b).prob i = ∑ u, (v.post b).prob u * (s.post u).prob i) :
    s.outputInfo x = t.outputInfo x +
      ∑ b, v.weight.prob b * (s.withinCoarse t v hm b).outputInfo x := by
  unfold outputInfo
  rw [hw, ← mix_expect v (fun u => gaussian x (s.post u).prob)]
  simp only [withinCoarse, mul_left_comm _ (2:ℝ), ← Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem coarse_outputInfo_le (s : Split p α) (t : Split p β) (v : Split s.weight β)
    (x : ι → E) (hw : t.weight = v.weight)
    (hm : ∀ b i, (t.post b).prob i = ∑ u, (v.post b).prob u * (s.post u).prob i) :
    t.outputInfo x ≤ s.outputInfo x := by
  rw [s.coarse_outputInfo t v x hw hm]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ =>
    mul_nonneg (v.weight.nonneg b) ((s.withinCoarse t v hm b).outputInfo_nonneg x))

theorem coarsen_outputInfo_le (s : Split p α) (v : Split s.weight β) (x : ι → E) :
    (s.coarsen v).outputInfo x ≤ s.outputInfo x :=
  s.coarse_outputInfo_le _ v x rfl (fun _ _ => rfl)

end Six.Label.Split

namespace Six.Word

open Letters Six.Label

variable {n : ℕ} (x y : Word n) {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {a g q d : ℝ}

theorem ell_coarsen (s : Split x.p α) (v : Split s.weight β) :
    x.ell s (s.coarsen v) = spread v (classMean s x.X) := by
  simp only [ell, err, mul_zero, sub_zero]
  change spread (s.coarsen v) x.X - spread s x.X = _
  rw [s.coarsen_spread v x.X, add_sub_cancel_left]

theorem ell_coarsen_nonneg (s : Split x.p α) (v : Split s.weight β) :
    0 ≤ x.ell s (s.coarsen v) := by
  rw [x.ell_coarsen s v]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (v.weight.nonneg b)
    (Finset.sum_nonneg fun a _ => mul_nonneg ((v.post b).nonneg a) (sq_nonneg _))

/-- Average an inequality over independent finite labels. -/
private theorem avg_pair (p : Entropy.Law α) (r : Entropy.Law β)
    (D : α → ℝ) (F : β → ℝ) (E : α → β → ℝ) (c : ℝ)
    (h : ∀ i j, D i ≤ E i j + c * F j) :
    (∑ i, p.prob i * D i) ≤ (∑ i, p.prob i * ∑ j, r.prob j * E i j) +
      c * ∑ j, r.prob j * F j := by
  have hh (i : α) : D i ≤ (∑ j, r.prob j * E i j) + c * ∑ j, r.prob j * F j := by
    calc
      D i = ∑ j, r.prob j * D i := by rw [← Finset.sum_mul, r.total, one_mul]
      _ ≤ ∑ j, r.prob j * (E i j + c * F j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (r.nonneg j)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hh i) (p.nonneg i)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]

/-- The extra heat d is arbitrary. This also covers the comparison
where both labels are fine, with no coarsening loss. -/
theorem pairD_replace (s : Split x.p α) (t : Split y.p β)
    (ha : a^2 = g) (hg : 0 < g) (hq : 0 ≤ q) (hd : 0 < d) :
    x.condD s (g*(1+q)+d) q ≤ x.pairD y s t a g q +
      g/d * ((1+q) * y.condD t 1 q) := by
  rw [← mul_assoc]
  refine avg_pair s.weight t.weight
    (fun i => (x.fiber s i).D (g*(1+q)+d) (g*(1+q)+d+q))
    (fun j => (y.fiber t j).D 1 (1+q))
    (fun i j => ((x.fiber s i).join (y.fiber t j) a).D g (q+g*(1+q)))
    (g/d * (1+q)) ?_
  intro i j
  rw [show g*(1+q)+d+q=q+g*(1+q)+d by ring, mul_assoc (g/d)]
  exact NoisyShift.replacement _ _ ha hg (by positivity) hd (by positivity)

/-- After coarsening, the error in predicting the input increases
and the information in the clean observation decreases. Subtracting
the two clean entropy identities keeps both changes exact. -/
theorem condD_change (s : Split x.p α) (t : Split x.p β) (hc : 0 < 1+q) :
    x.condD t 1 q = x.condD s 1 q + x.ell s t / (1+q) +
      (t.outputInfo x.X - s.outputInfo x.X) := by
  have he : x.ell s t / (1+q) = x.err t q / (1+q) - x.err s q / (1+q) := by
    rw [← sub_div]
    unfold ell err
    ring
  rw [he]
  linarith only [x.H_own s hc, x.H_own t hc]

/-- Passing from the fine to the coarse label costs at most the
extra mean squared error divided by the Gaussian reference variance. -/
theorem condD_coarse (s : Split x.p α) (t : Split x.p β) (hc : 0 < 1+q)
    (hi : t.outputInfo x.X ≤ s.outputInfo x.X) :
    x.condD t 1 q ≤ x.condD s 1 q + x.ell s t / (1+q) := by
  rw [x.condD_change s t hc]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hi)

/-- Transport in each class of the coarser label. This argument needs
only the ordering of the information in the two clean observations. -/
theorem coarse_replace (s : Split x.p α) (t : Split y.p β) (u : Split y.p γ)
    (ha : a^2 = g) (hg : 0 < g) (hq : 0 ≤ q) (hd : 0 < d)
    (hi : u.outputInfo y.X ≤ t.outputInfo y.X) :
    x.condD s (g*(1+q)+d) q - g/d * ((1+q)*y.condD t 1 q + y.ell t u)
      ≤ x.pairD y s u a g q := by
  have hc : 0 < 1+q := by positivity
  apply sub_le_iff_le_add.mpr
  refine (x.pairD_replace y s u ha hg hq hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (div_nonneg hg.le hd.le)))
  have he := mul_le_mul_of_nonneg_left (y.condD_coarse t u hc hi) hc.le
  rwa [mul_add, mul_div_cancel₀ _ hc.ne'] at he

/-- At the last transition the extra noise has variance q/64. -/
theorem far_replace (s : Split x.p α) (t : Split y.p β) (u : Split y.p γ)
    (ha : a^2 = g) (hg : 0 < g) (hq : 0 < q)
    (hi : u.outputInfo y.X ≤ t.outputInfo y.X) :
    x.condD s (g*(1+q)+q/64) q - g/(q/64) * ((1+q)*y.condD t 1 q + y.ell t u)
      ≤ x.pairD y s u a g q :=
  x.coarse_replace y s t u ha hg hq.le (by positivity) hi

/-- The conditional comparison for a coarse label sampled from the
fine label. The added cost is its mean squared prediction error. -/
theorem far_replace_coarsen (s : Split x.p α) (t : Split y.p β) (v : Split t.weight γ)
    (ha : a^2 = g) (hg : 0 < g) (hq : 0 < q) :
    x.condD s (g*(1+q)+q/64) q -
      g/(q/64) * ((1+q)*y.condD t 1 q + spread v (classMean t y.X))
      ≤ x.pairD y s (t.coarsen v) a g q := by
  rw [← y.ell_coarsen t v]
  exact x.far_replace y s t _ ha hg hq (t.coarsen_outputInfo_le v y.X)

end Six.Word
