import Letters.FlagEntropy
import Letters.PublicLists

/-! Average the two noisy private observations over the public Gaussian
list. Integrability follows from the energy of the signal, so these
identities hold at each positive length with positive private power. -/

noncomputable section

namespace Letters.MarkedEntropy

open MeasureTheory ProbabilityTheory Real JointList IndexRate Scaling Comparison Detection
  Separation LongLetter MarkedRows Smoothed Price

variable {k n : ℕ} [Nonempty (Index k n)] {g τ : ℝ}

/-- The seed is independent of the public list. This gives a joint energy
bound even though the label depends on the list. -/
theorem integrable_signal (e : Space n) (x b p v a : ℝ) :
    Integrable (fun V => entropyGiven (seeds (Index k n) (Space n))
      (label e x b p v V) (fun u => a • JointList.signal p v u)) (lists k n) := by
  have hm : Measurable (fun z : ListSpace k n × Seed (Index k n) (Space n) =>
      a • JointList.signal p v z.2) := ((measurable_signal p v).comp measurable_snd).const_smul a
  have hi : Integrable (fun z => ‖a • JointList.signal p v z.2‖ ^ 2)
      ((lists k n).prod (seeds (Index k n) (Space n))) := by
    simp only [norm_smul, mul_pow]
    exact ((signal_energy p v).comp_snd (lists k n)).const_mul _
  exact (PublicLists.entropyGiven (measurable_label e x b p v) hm hi).1

theorem integrable_residual (g a σ q : ℝ) :
    Integrable (fun V => Channel.residual a (sender₂ σ q V)
      (sender₁ (axis n) (x k n) (threshold (β k) (x k n)) (P k n) (w g k n) V))
      (lists k n) := by
  simp_rw [Channel.residual_eq]
  exact integrable_signal (k := k) (axis n) (x k n) (threshold (β k) (x k n))
    (P k n) (w g k n) a

/-- At the first receiver, knowledge of the index removes all interference.
Only the marked private Gaussian component remains. -/
theorem first_row (hn : 0 < n) (hw : 0 < w g k n) (a σ q : ℝ) :
    let f := fun V : ListSpace k n => Channel.row a
      (sender₁ (axis n) (x k n) (threshold (β k) (x k n)) (P k n) (w g k n) V)
      (sender₂ σ q V) true true
    Integrable f (lists k n) ∧ (∫ V, f V ∂lists k n) = privateRate g k n := by
  intro f
  have hi : Integrable f (lists k n) := by
    have h := integrable_signal (k := k) (axis n) (x k n) (threshold (β k) (x k n))
      (P k n) (w g k n) 1
    simp only [one_smul] at h
    unfold f
    simp_rw [first_private]
    exact (h.sub (integrable_const
      (entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))))).const_mul _
  refine ⟨hi, ?_⟩
  have hs : infoShift g k n = fun V => f V - log (1 + w g k n) := by
    funext V
    rw [show f V = _ from FlagEntropy.first_row hn hw a σ q V, add_sub_cancel_left]
  rw [privateRate, hs, integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul, add_sub_cancel]

/-- At the second receiver the residual is subtracted. Its normalized
gain over noise equals the first private rate less the entropy difference.
The sign of the cross coefficient can be chosen independently. -/
theorem second_residual (hn : 0 < n) (hw : 0 < w g k n) (hg : 0 < g) (hτ : τ ^ 2 = 1)
    (σ q : ℝ) :
    let r := fun V : ListSpace k n => 2 / (n : ℝ) *
      (Channel.residual (τ * √g) (sender₂ σ q V)
        (sender₁ (axis n) (x k n) (threshold (β k) (x k n)) (P k n) (w g k n) V) -
        entropy (stdGaussian (Space n)) (fun _ => (0 : Space n)))
    Integrable r (lists k n) ∧
      (∫ V, r V ∂lists k n) = privateRate g k n - difference g k n := by
  intro r
  have hr : Integrable r (lists k n) :=
    ((integrable_residual (k := k) (n := n) g (τ * √g) σ q).sub
      (integrable_const _)).const_mul _
  refine ⟨hr, ?_⟩
  let f := fun V : ListSpace k n => Channel.row 1
    (sender₁ (axis n) (x k n) (threshold (β k) (x k n)) (P k n) (w g k n) V)
    (sender₂ σ q V) true true
  obtain ⟨hf, he⟩ : Integrable f (lists k n) ∧ (∫ V, f V ∂lists k n) = privateRate g k n :=
    first_row hn hw 1 σ q
  have hgap : gap g k n = fun V => L g - (f V - r V) := by
    funext V
    rw [show f V = _ from FlagEntropy.first_row hn hw 1 σ q V,
      show r V = _ from FlagEntropy.second_residual hn hw hg hτ σ q V,
      sub_sub_cancel, sub_sub_cancel]
  have hi : Integrable (fun V => f V - r V) (lists k n) := hf.sub hr
  rw [difference, hgap, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, integral_sub hf hr, he,
    sub_sub_cancel, sub_sub_cancel]

end Letters.MarkedEntropy
