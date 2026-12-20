import Six.LabelIntegral
import Six.FineBlockProfile

/-! # Finite reduction of the posterior of a continuous label

Preserve the barycenter and any finite collection of continuous moments
of the posterior. Quadratic moments will preserve all prediction risks
simultaneously, without choosing a conditional optimizer.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy MeasureTheory Label Finset
open Letters.FiniteLabels (laws)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : Law ι}
    {Ω : Type} [MeasurableSpace Ω]

theorem finite_match (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : Ω → Law ι) (hP : Measurable (fun ω => (P ω).prob))
    (hm : ∀ i, ∫ w, (P w).prob i ∂ν = p.prob i)
    (F : κ → (ι → ℝ) → ℝ) (hF : ∀ k, ContinuousOn (F k) (laws ι)) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α),
      ∀ k, s.avg (F k) = ∫ w, F k (P w).prob ∂ν := by
  classical
  let G (q : ι → ℝ) : ι ⊕ κ → ℝ := Sum.elim q (fun k => F k q)
  have hc : ContinuousOn G (laws ι) := by
    apply continuousOn_pi.mpr
    rintro (i|k)
    · exact (continuous_apply i).continuousOn
    · exact hF k
  have hh := compact_hull ((compact_laws ι).image_of_continuousOn hc)
  let X (w : Ω) := G (P w).prob
  have hi (l : ι ⊕ κ) : Integrable (X · l) ν :=
    integrable_posterior ν P hP (f := fun q => G q l) (continuousOn_pi.mp hc l)
  have hb : (∫ w, X w ∂ν) ∈ convexHull ℝ (G '' laws ι) := by
    refine (convex_convexHull ℝ _).integral_mem hh.isClosed ?_ (Integrable.of_eval hi)
    exact ae_of_all _ fun w => subset_convexHull ℝ _
      ⟨(P w).prob,⟨(P w).nonneg,(P w).total⟩,rfl⟩
  obtain ⟨α, _, z, w, hz, _, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hb
  have hq : ∀ a, ∃ q ∈ laws ι, G q = z a := fun a => hz (Set.mem_range_self a)
  choose q hq hqz using hq
  let post (a : α) : Law ι := ⟨q a,(hq a).1,(hq a).2⟩
  let weights : Law α := ⟨w,fun a => (hw a).le,hw1⟩
  have coord (l : ι ⊕ κ) : ∑ a, w a * G (q a) l = ∫ u, X u l ∂ν := by
    have hu := congrFun he l
    rw [eval_integral hi] at hu
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hqz] using hu
  have mix (i : ι) : ∑ a, weights.prob a * (post a).prob i = p.prob i :=
    (coord (.inl i)).trans (hm i)
  exact ⟨α,inferInstance,⟨weights,post,mix⟩,fun k => coord (.inr k)⟩

end Six.OutputError
