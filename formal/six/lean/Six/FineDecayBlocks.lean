import Six.HeatBlocksContraction
import Six.LabelOptimal
import Six.FineBlock

/-! A short increase of the diagonal noise gives a dimension-free
bound on divergence at a much larger noise. Each coordinate may have
its own initial noise, increment, reference and terminal variance. -/

noncomputable section
namespace Six.HeatBlocks

open MeasureTheory ProbabilityTheory Letters Letters.Entropy
open Finset Real FineDiagonal Set Filter Topology

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (q : Law ι) (x : ι → E)
    (Q S T : κ → ℝ) {ρ l M b g r δ : ℝ}

/-- The total initial loss is a weighted sum of coordinate Fisher
informations at a common interior point of the segment. -/
theorem segment_drop (d : κ → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hs : ∀ k, 0 < S k) (hQ : ∀ k, 0 < Q k + S k) :
    ∃ t ∈ Ioo (0:ℝ) 1, (∑ k, d k * J e q x Q (fun i => S i + t*d i) k) =
      D e q x Q S - D e q x Q (fun i => S i+d i) := by
  let U (t : ℝ) (k : κ) := S k + t*d k
  let f (t : ℝ) := D e q x Q (U t)
  let F (t : ℝ) := -(∑ k, d k * J e q x Q (U t) k)
  have h (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (F t) t := by
    refine D_derivative e q x Q (T := U) (d := d) ?_ ?_ ?_
    · intro k
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (d k)).const_add (S k)
    · exact fun k => add_pos_of_pos_of_nonneg (hs k) (mul_nonneg ht.1 (hd k))
    · intro k
      unfold U
      rw [← add_assoc]
      exact add_pos_of_pos_of_nonneg (hQ k) (mul_nonneg ht.1 (hd k))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f F zero_lt_one
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => h s (Ioo_subset_Icc_self hs))
  refine ⟨t,ht,?_⟩
  simp only [f,F,U,zero_mul,one_mul,sub_zero,add_zero,div_one] at he
  linarith only [he]


/-- The bound on a coordinate is expressed in units of its own
increment. This avoids any dependence on the number of coordinates. -/
theorem segment_score (d : κ → ℝ) (hQ : ∀ i, 0 ≤ Q i)
    (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i)
    (hl : ∀ i, S i / T i ≤ l) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hρ : 0 ≤ ρ)
    (hM : ∀ i, (Q i+S i)^2 ≤ M * d i * (Q i+T i))
    (hx : ∑ i, q.prob i • x i = 0) (hm : Heat.Correlation q (centers e x T) ρ) :
    ∑ i, (Q i+T i)*J e q x Q T i ≤
      (ρ+(1-ρ)*l)*M * ∑ i, d i * J e q x Q S i := by
  have hc : 0 ≤ ρ+(1-ρ)*l := by
    linarith only [hl0, mul_nonneg (sub_nonneg.mpr hl1) hρ]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply (mul_le_mul_iff_right₀ (add_pos_of_nonneg_of_pos (hQ i) (ht i))).mp
  have hf := factor e q x Q S T i (hQ i) hs ht hl hl1 hρ hx hm
  have hj := J_nonneg e q x Q S i
  linarith only [hf,mul_le_mul_of_nonneg_right (hM i) (mul_nonneg hc hj)]

/-- If the intermediate noise stays below a fraction l of the final
noise, replace the terminal divergence by the loss over the short
segment. There is no lower bound on any initial noise except positivity. -/
theorem decay_segment (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hQ : ∀ i, 0 ≤ Q i) (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i)
    (hl : ∀ i, S i + d i ≤ l * T i) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hρ : 0 ≤ ρ)
    (hM : ∀ i, (Q i + S i + d i)^2 ≤ M * d i * (Q i+T i))
    (hx : ∑ i, q.prob i • x i = 0) (hm : Heat.Correlation q (centers e x T) ρ) :
    D e q x Q T ≤ (ρ+(1-ρ)*l)*M *
      (D e q x Q S - D e q x Q (fun i => S i + d i)) := by
  obtain ⟨t,h,hf⟩ := segment_drop e q x Q S d hd hs
    (fun i => add_pos_of_nonneg_of_pos (hQ i) (hs i))
  have hs' (i : κ) := add_pos_of_pos_of_nonneg (hs i) (mul_nonneg h.1.le (hd i))
  have hu (i : κ) := mul_le_of_le_one_left (hd i) h.2.le
  refine (D_le_weighted_J e q x Q T ht
    (fun i => add_pos_of_nonneg_of_pos (hQ i) (ht i))).trans ?_
  rw [← hf]
  refine segment_score e q x Q _ T d hQ hs' ht ?_ hl0 hl1 hρ ?_ hx hm
  · intro i
    exact (div_le_iff₀ (ht i)).mpr ((add_le_add_right (hu i) _).trans (hl i))
  · intro i
    exact (pow_le_pow_left₀ (add_nonneg (hQ i) (hs' i).le)
      (by linarith only [hu i]) 2).trans (hM i)

/-- A bound using just the initial divergence. -/
theorem decay_bound (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hQ : ∀ i, 0 ≤ Q i) (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i)
    (hl : ∀ i, S i + d i ≤ l * T i) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hρ : 0 ≤ ρ)
    (hm0 : 0 ≤ M) (hM : ∀ i, (Q i + S i + d i)^2 ≤ M * d i * (Q i+T i))
    (hx : ∑ i, q.prob i • x i = 0) (hm : Heat.Correlation q (centers e x T) ρ) :
    D e q x Q T ≤ (ρ+(1-ρ)*l)*M * D e q x Q S := by
  have hc : 0 ≤ ρ+(1-ρ)*l := by
    linarith only [hl0, mul_nonneg (sub_nonneg.mpr hl1) hρ]
  have hs' (i : κ) := add_pos_of_pos_of_nonneg (hs i) (hd i)
  exact (decay_segment e q x Q S T d hd hQ hs ht hl hl0 hl1 hρ hM hx hm).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _
      (D_nonneg e q x Q _ hs' (fun i => add_pos_of_nonneg_of_pos (hQ i) (hs' i))))
        (mul_nonneg hc hm0))

/-- For initial noise and reference offset both at most b g, take the
intermediate increment to be 2 b g. This gives a coefficient linear
in b/r and does not require the terminal variances to be comparable. -/
theorem decay_ratio (hb : 0 ≤ b) (hg : 0 < g) (hr : 0 < r)
    (hsmall : 3*b*g ≤ r)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ b*g)
    (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ b*g) (ht : ∀ i, r ≤ T i)
    (hρ : 0 ≤ ρ) (hx : ∑ i, q.prob i • x i = 0)
    (hm : Heat.Correlation q (centers e x T) ρ) :
    D e q x Q T ≤ (ρ+(1-ρ)*(3*b*g/r))*(8*b*g/r)*D e q x Q S := by
  refine decay_bound e q x Q S T (fun _ => 2*b*g) (fun _ => by positivity) hQ hs
    (fun i => hr.trans_le (ht i)) ?_ (by positivity) ((div_le_one hr).mpr hsmall)
    hρ (by positivity) ?_ hx hm
  · intro i
    calc
      _ ≤ 3*b*g := by linarith only [hs' i]
      _ = 3*b*g/r*r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht i) (by positivity)
  · intro i
    have hu : 0 ≤ Q i + S i + 2*b*g :=
      add_nonneg (add_nonneg (hQ i) (hs i).le) (by positivity)
    calc
      _ ≤ (4*b*g)^2 := pow_le_pow_left₀ hu (by linarith only [hQ' i, hs' i]) 2
      _ = (8*b*g/r)*(2*b*g)*r := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hQ i,ht i]) (by positivity)

/-- The finite-gain form of the diagonal residual estimate, with the
explicit constant 16 b/r. It includes a zero-dimensional word. -/
theorem fine_decay (hb : 0 ≤ b) (hg : 0 < g) (hr : 0 < r)
    (hδ : δ ≤ 1) (hsmall : 3*b*g ≤ δ*r)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ b*g)
    (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ b*g) (ht : ∀ i, r ≤ T i)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ δ) (hx : ∑ i, q.prob i • x i = 0)
    (hm : Heat.Correlation q (centers e x T) ρ) :
    D e q x Q T ≤ (16*b/r)*δ*g*D e q x Q S := by
  have hc : 3*b*g/r ≤ δ := (div_le_iff₀ hr).mpr hsmall
  have h : ρ+(1-ρ)*(3*b*g/r) ≤ 2*δ := by
    linarith only [hρ', hc, mul_nonneg hρ (by positivity : 0 ≤ 3*b*g/r)]
  have he := D_nonneg e q x Q S hs (fun i => add_pos_of_nonneg_of_pos (hQ i) (hs i))
  refine (decay_ratio e q x Q S T hb hg hr
    ((div_le_one hr).mp (hc.trans hδ)) hQ hQ' hs hs' ht hρ hx hm).trans ?_
  apply mul_le_mul_of_nonneg_right _ he
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8*b*g/r)).trans_eq (by ring)

/-- Comparison under coordinatewise addition of noise. The reference
offset can have negative coordinates as long as all initial reference
variances are positive. -/
theorem D_order (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i)
    (hst : ∀ i, S i ≤ T i) : D e q x Q T ≤ D e q x Q S := by
  obtain ⟨t,_,he⟩ := segment_drop e q x Q S (fun i => T i - S i)
    (fun i => sub_nonneg.mpr (hst i)) hs hQ
  rw [show (fun i => S i + (T i - S i)) = T by funext i; ring] at he
  apply sub_nonneg.mp
  rw [← he]
  exact sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hst i)) (J_nonneg e q x Q _ i)

/-- It is enough to control the maximal correlation at one common
noise variance r, even when the final variances differ. -/
theorem fine_decay_uniform (hb : 0 ≤ b) (hg : 0 < g) (hr : 0 < r)
    (hδ : δ ≤ 1) (hsmall : 3*b*g ≤ δ*r)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ b*g)
    (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ b*g) (ht : ∀ i, r ≤ T i)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ δ) (hx : ∑ i, q.prob i • x i = 0)
    (hm : Heat.Correlation q (ShiftLaw.units (√r) x) ρ) :
    D e q x Q T ≤ (16*b/r)*δ*g*D e q x Q S := by
  refine (D_order e q x Q (fun _ => r) T (fun _ => hr)
    (fun i => add_pos_of_nonneg_of_pos (hQ i) hr) ht).trans ?_
  refine fine_decay e q x Q S _ hb hg hr hδ hsmall hQ hQ' hs hs'
    (fun _ => le_rfl) hρ hρ' hx ?_
  have hu : centers e x (fun _ => r) = ShiftLaw.units (√r) x := by
    funext i
    simp only [centers, FineRotation.diag_const, ShiftLaw.units]
  rw [hu]
  exact hm

/-- The conditioning variable may have a continuous law. Given its
value the input has finite support, with probabilities and vectors
that may depend on the conditioning variable. Only integrability of
the initial divergence and measurability at the terminal heat are
needed to pass the estimate through the average. -/
theorem conditional_decay {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Law ι) (v : Ω → ι → E) (R : κ → ℝ)
    (hb : 0 ≤ b) (hg : 0 < g) (hr : 0 < r)
    (hδ : δ ≤ 1) (hsmall : 3*b*g ≤ δ*r)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ b*g)
    (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ b*g)
    (hR : ∀ i, r ≤ R i) (ht : ∀ i, R i ≤ T i)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ δ)
    (hx : ∀ᵐ w ∂μ, ∑ i, (p w).prob i • v w i = 0)
    (hm : ∀ᵐ w ∂μ, Heat.Correlation (p w) (centers e (v w) R) ρ)
    (hi : Integrable (fun w => D e (p w) (v w) Q S) μ)
    (hj : AEStronglyMeasurable (fun w => D e (p w) (v w) Q T) μ) :
    Integrable (fun w => D e (p w) (v w) Q T) μ ∧
      (∫ w, D e (p w) (v w) Q T ∂μ) ≤
        (16*b/r)*δ*g*(∫ w, D e (p w) (v w) Q S ∂μ) := by
  have ha (i : κ) := hr.trans_le (hR i)
  have he : ∀ᵐ w ∂μ, D e (p w) (v w) Q T ≤
      (16*b/r)*δ*g*D e (p w) (v w) Q S := by
    filter_upwards [hx,hm] with w hw hc
    exact (D_order e (p w) (v w) Q R T ha
      (fun i => add_pos_of_nonneg_of_pos (hQ i) (ha i)) ht).trans
      (fine_decay e (p w) (v w) Q S R hb hg hr hδ hsmall hQ hQ' hs hs' hR hρ hρ' hw hc)
  have hT (i : κ) := (ha i).trans_le (ht i)
  have hc := hi.const_mul ((16*b/r)*δ*g)
  have hi' : Integrable (fun w => D e (p w) (v w) Q T) μ := by
    refine hc.mono' hj ?_
    filter_upwards [he] with w hw
    rw [Real.norm_of_nonneg (D_nonneg e (p w) (v w) Q T hT
      (fun i => add_pos_of_nonneg_of_pos (hQ i) (hT i)))]
    exact hw
  refine ⟨hi', ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi' hc he

end Six.HeatBlocks

namespace Six.FineBlock

open Letters Letters.Channel Letters.ShiftLaw Label Real HeatBlocks Finset

variable {n : ℕ} {κ α : Type} [Fintype κ] [Fintype α]
    (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n) (s : Split x.p α)
    (Q S T : κ → ℝ) {b g r δ : ℝ}

def diagonalD := ∑ a, s.weight.prob a * D e (x.fiber s a).p (x.fiber s a).X Q S

/-- Average over a maximizing split. No assumption on zero-weight
classes or on the number of labels is needed. -/
theorem split_decay (hb : 0 ≤ b) (hg : 0 < g) (hr : 0 < r) (hd : 0 < δ)
    (hδ : δ ≤ 1) (hsmall : 3*b*g ≤ δ*r)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ b*g)
    (hs : ∀ i, 0 < S i) (hs' : ∀ i, S i ≤ b*g) (ht : ∀ i, r ≤ T i)
    (ho : s.Optimal (units (√r) x.X) (1+δ)) :
    diagonalD e x s Q T ≤ (16*b/r)*δ*g*diagonalD e x s Q S := by
  unfold diagonalD
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rcases (s.weight.nonneg a).eq_or_lt with hz | hp
  · simp [← hz]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine fine_decay_uniform e _ _ Q S T hb hg hr hδ hsmall hQ hQ' hs hs' ht
    hd.le le_rfl (x.fiber s a).centered ?_
  have he : units (√r) (x.fiber s a).X =
      fun i => units (√r) x.X i - (√r)⁻¹ • x.μ s a := by
    funext i
    simp only [units, Word.fiber, smul_sub]
  rw [he]
  exact NoGain.delta (NoGain.translate (Split.Optimal.noGain ho hp)
    ((√r)⁻¹ • x.μ s a)) hd

theorem condD_decay {t : ℝ} (hb : 0 ≤ b) (hg : 0 < g) (hr : 0 < r) (hd : 0 < δ)
    (hδ : δ ≤ 1) (hsmall : 3*b*g ≤ δ*r)
    (hQ : ∀ i, 0 ≤ Q i) (hQ' : ∀ i, Q i ≤ b*g) (ht : 0 < t) (ht' : t ≤ b*g)
    (ho : s.Optimal (units (√r) x.X) (1+δ)) :
    condD e x s Q r ≤ (16*b/r)*δ*g*condD e x s Q t :=
  split_decay e x s Q (fun _ => t) (fun _ => r) hb hg hr hd hδ hsmall hQ hQ'
    (fun _ => ht) (fun _ => ht') (fun _ => le_rfl) ho

end Six.FineBlock
