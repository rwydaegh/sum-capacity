import Six.SyncPosterior

/-! Any affine bound on the information revealed by a finite label
also applies to a Gaussian probe of the second input. We match its
posterior objective by one finite split. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open ShiftLaw

variable (q : Law κ) (p : Law ι) (x : ι → Space n) (y : κ × ι → Space m)

def lift (a : ι → ℝ) (ij : κ × ι) := q.prob ij.1 * a ij.2

omit [Fintype ι] in
theorem lift_continuous : Continuous (lift (ι := ι) q) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i.2)

theorem lift_maps : Set.MapsTo (lift q) (FiniteLabels.laws ι) (FiniteLabels.laws (κ × ι)) := by
  intro b hb
  let r : Law ι := ⟨b,hb.1,hb.2⟩
  exact ⟨(mix q r).nonneg,(mix q r).total⟩

theorem lifted_atom (z : Space n) (ij : κ × ι) :
    atom (mix q p) (x ∘ Prod.snd) ij z = q.prob ij.1 * atom p x ij.2 z := by
  simp only [GaussianBlock.atom_eq,mix,Function.comp_apply,mul_assoc]

theorem lifted_pdf (z : Space n) :
    pdf (mix q p) (x ∘ Prod.snd) z = pdf p x z := by
  change (∑ ij, atom (mix q p) (x ∘ Prod.snd) ij z) = ∑ i, atom p x i z
  simp only [Fintype.sum_prod_type,lifted_atom,← mul_sum,← sum_mul,q.total,one_mul]

theorem lifted_observation :
    (∫ z, gaussian y (post (mix q p) (x ∘ Prod.snd) z)
      ∂output (mix q p) (x ∘ Prod.snd)) =
      ∫ z, gaussian y (lift q (post p x z)) ∂output p x := by
  have he (z : Space n) : post (mix q p) (x ∘ Prod.snd) z = lift q (post p x z) := by
    funext ij
    simp only [post,lifted_atom,lifted_pdf,lift,mul_div_assoc]
  rw [integral_output,integral_output]
  simp_rw [he,lifted_pdf]

theorem affine {A c : ℝ} (hc : 0 ≤ c)
    (h : ∀ {α : Type} [Fintype α] (l : Split p α),
      (l.leftProd q).outputInfo y ≤ A + c*l.inputInfo) :
    2 * (gaussian y (mix q p).prob -
      ∫ z, gaussian y (post (mix q p) (x ∘ Prod.snd) z)
        ∂output (mix q p) (x ∘ Prod.snd)) ≤ A + c * ∑ i, p.prob i * ‖x i‖^2 := by
  let : IsProbabilityMeasure (output p x) := output_probability p x
  let R : Space n → Law ι := fun z => ⟨post p x z,post_nonneg p x z,post_sum p x z⟩
  have hm : Measurable (fun z => (R z).prob) := by
    have ha (i : ι) : Continuous (atom p x i) := by unfold atom Score.component; fun_prop
    have hd : Continuous (pdf p x) := continuous_finsetSum _ fun i _ => ha i
    exact (continuous_pi fun i => (ha i).div hd fun z => (pdf_pos _ _ _).ne').measurable
  have hb (i : ι) : (∫ z, (R z).prob i ∂output p x) = p.prob i := by
    rw [integral_output]
    simp only [R,pdf_post,integral_atom]
  have hg : ContinuousOn (fun a => gaussian y (lift q a)) (FiniteLabels.laws ι) :=
    (FiniteLabels.continuousOn_entropy y).comp (lift_continuous q).continuousOn (lift_maps q)
  let F (a : ι → ℝ) := gaussian y (lift q a) - c*disc a
  have hf : ContinuousOn F (FiniteLabels.laws ι) :=
    hg.sub (continuousOn_const.mul continuous_disc.continuousOn)
  obtain ⟨β,inst,l,_,_,he⟩ := finite_posterior (output p x) R hm hb hf
  have hi := integrable_posterior (output p x) R hm hg
  have hj := integrable_posterior (output p x) R hm continuous_disc.continuousOn
  unfold Split.avg F at he
  rw [integral_sub hi (hj.const_mul _),integral_const_mul] at he
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (l.weight.prob _) c,← mul_sum,R] at he
  have hh := h l
  change 2 * (gaussian y (mix q p).prob -
    ∑ a, l.weight.prob a * gaussian y (lift q (l.post a).prob)) ≤
      A + c * (2 * (disc p.prob - ∑ a, l.weight.prob a * disc (l.post a).prob)) at hh
  have hd := posterior_disc p x
  rw [← integral_output] at hd
  have hu := gaussian_upper p x 0
  rw [← gaussian_zero (E := Space n) p] at hu
  simp only [sub_zero] at hu
  rw [lifted_observation]
  linarith only [he,hh,mul_le_mul_of_nonneg_left hu hc,
    congrArg (fun z => c*z) hd]

end Six.SyncProbe
