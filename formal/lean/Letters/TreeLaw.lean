import Letters.RandomTree
import Letters.PackingLaw

/-! The correct tuple and each competing tuple at a single receiver.
The two tree laws and the channel noise are independent. Distinct common
indices access independent branches. Distinct private indices in the
same branch access independent draws at the shared label. -/

noncomputable section
namespace Letters.Sender
open MeasureTheory ProbabilityTheory Entropy Channel Finset

variable {n : ℕ} (u v : Sender n)
variable {C P D R : Type}

/-- The output uses the actual messages i and j. The receiver tests the
candidate pair k and the other sender's candidate common index l. -/
def trial (a : ℝ) (i : C × P) (j : D × R) (k : C × P) (l : D)
    (w : (u.Tree C P × v.Tree D R) × Space n) : Packing.Sample u v :=
  ((u.entry w.1.1 k.1 k.2, (w.1.2 l).1),
    u.X (u.entry w.1.1 i.1 i.2).2 + a • v.X (v.entry w.1.2 j.1 j.2).2 + w.2)

variable [Fintype C] [Fintype P] [Fintype D] [Fintype R]

theorem trial_truth (a : ℝ) (i : C × P) (j : D × R) :
    MeasurePreserving (u.trial v a i j i j.1)
      (((u.treeLaw C P).prod (v.treeLaw D R)).prod (stdGaussian (Space n)))
      (Packing.truth u v a) :=
  Packing.truth_law u v a (u.entry_preserving i.1 i.2) (v.entry_preserving j.1 j.2)

private theorem independent_slots {A I : Type} [MeasurableSpace A] [Fintype I]
    (μ : Measure A) [IsProbabilityMeasure μ] {i j : I} (h : i ≠ j) :
    IndepFun (fun ω : I → A => ω i) (fun ω => ω j) (Measure.pi (fun _ : I => μ)) := by
  have hi := iIndepFun_pi (μ := fun _ : I => μ)
    (X := fun _ => (id : A → A)) (fun _ => measurable_id.aemeasurable)
  exact hi.indepFun h

private theorem disjoint_entries {k i : C × P} (h : k.1 ≠ i.1) :
    MeasurePreserving (fun T => (u.entry T k.1 k.2, u.entry T i.1 i.2))
      (u.treeLaw C P) (u.joint.dist.prod u.joint.dist) := by
  let f (p : P) (b : u.W × (P → u.W → u.I)) := (b.1, b.2 p b.1)
  have hi : IndepFun (fun T => u.entry T k.1 k.2) (fun T => u.entry T i.1 i.2)
      (u.treeLaw C P) :=
    (independent_slots (u.branchLaw P) h).comp
      (measurable_of_finite (f k.2)) (measurable_of_finite (f i.2))
  exact (hi.hasLaw_prod (u.entry_preserving _ _).hasLaw
    (u.entry_preserving _ _).hasLaw).measurePreserving (measurable_of_finite _)

private theorem marginal_projection :
    MeasurePreserving (@Prod.snd u.W u.I) u.joint.dist u.marginal.dist := by
  refine preserving_of_tests fun g => ?_
  rw [Law.integral_dist, Law.integral_dist, Fintype.sum_prod_type, sum_comm]
  simp only [joint, marginal, smul_eq_mul, sum_mul]

private theorem label_projection :
    MeasurePreserving (@Prod.fst u.W u.I) u.joint.dist u.r.dist := by
  refine preserving_of_tests fun g => ?_
  rw [Law.integral_dist, Law.integral_dist, Fintype.sum_prod_type]
  simp only [joint, smul_eq_mul, ← sum_mul, ← mul_sum, Law.total, mul_one]

private theorem product_projection {A B : Type} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (p : Law A) (q : Law B) (r : Law (A × B))
    (h : ∀ i, r.prob i = p.prob i.1 * q.prob i.2) :
    MeasurePreserving id (p.dist.prod q.dist) r.dist := by
  refine preserving_of_tests fun g => ?_
  rw [integral_prod _ (Integrable.of_finite), Law.integral_dist, Law.integral_dist,
    Fintype.sum_prod_type]
  simp only [Law.integral_dist, h, smul_eq_mul, mul_sum, mul_assoc, id_eq]

private theorem private_draws (w : u.W) {p r : P} (h : p ≠ r) :
    MeasurePreserving (fun x : P → u.W → u.I => (x p w, x r w))
      (Measure.pi (fun _ : P => Measure.pi (fun w => (u.q w).dist)))
      ((u.q w).dist.prod (u.q w).dist) := by
  let μ := Measure.pi (fun w => (u.q w).dist)
  have he (k : P) := (measurePreserving_eval (fun w => (u.q w).dist) w).comp
    (measurePreserving_eval (fun _ : P => μ) k)
  have hi := (independent_slots μ h).comp
    (measurable_pi_apply w) (measurable_pi_apply w)
  exact (hi.hasLaw_prod (he p).hasLaw (he r).hasLaw).measurePreserving (measurable_of_finite _)

private theorem shared_branch {p r : P} (h : p ≠ r) :
    MeasurePreserving (fun x : u.W × (P → u.W → u.I) => ((x.1, x.2 p x.1), x.2 r x.1))
      (u.branchLaw P) (Packing.own u true).dist := by
  refine preserving_of_tests fun g => ?_
  rw [branchLaw, integral_prod _ (Integrable.of_finite), Law.integral_dist,
    Law.integral_dist, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  have he : (∫ x, g ((w, x p w), x r w)
        ∂Measure.pi (fun _ : P => Measure.pi (fun w => (u.q w).dist))) =
      ∫ ij, g ((w, ij.1), ij.2) ∂(u.q w).dist.prod (u.q w).dist :=
    (u.private_draws w h).hasLaw.integral_comp
      (measurable_of_finite (fun ij : u.I × u.I => g ((w, ij.1), ij.2))).aestronglyMeasurable
  rw [he, integral_prod _ (Integrable.of_finite)]
  simp only [Law.integral_dist, Packing.own, joint, selected, ite_true, smul_eq_mul, mul_sum, mul_assoc]

/-- At a wrong pair of indices the law depends only on whether the
candidate and actual common indices agree. -/
theorem own_preserving [DecidableEq C] (i k : C × P) (h : k ≠ i) :
    MeasurePreserving (fun T => (u.entry T k.1 k.2, (u.entry T i.1 i.2).2))
      (u.treeLaw C P) (Packing.own u (decide (k.1 = i.1))).dist := by
  by_cases hc : k.1 = i.1
  · have hp : k.2 ≠ i.2 := fun he => h (Prod.ext hc he)
    rw [hc, decide_eq_true rfl]
    exact (u.shared_branch hp).comp (measurePreserving_eval (fun _ : C => u.branchLaw P) i.1)
  · rw [decide_eq_false hc]
    exact (product_projection u.joint u.marginal (Packing.own u false) (fun _ => rfl)).comp
      (((MeasurePreserving.id u.joint.dist).prod u.marginal_projection).comp
        (u.disjoint_entries hc))

/-- The competing common index of the other sender selects either the
actual label or one independent of the actual input. -/
theorem other_preserving [DecidableEq C] (i : C × P) (l : C) :
    MeasurePreserving (fun T => ((T l).1, (u.entry T i.1 i.2).2))
      (u.treeLaw C P) (Packing.other u (decide (l = i.1))).dist := by
  by_cases hc : l = i.1
  · rw [hc, decide_eq_true rfl]
    exact u.entry_preserving _ _
  · rw [decide_eq_false hc]
    exact (product_projection u.r u.marginal (Packing.other u false) (fun _ => rfl)).comp
      ((u.label_projection.prod u.marginal_projection).comp
        (u.disjoint_entries (k := (l, i.2)) (i := i) hc))

/-- The four laws for a competitor at the first receiver. Swapping the
two senders and their messages gives the statement at the second receiver. -/
theorem trial_wrong [DecidableEq C] [DecidableEq D] (a : ℝ)
    (i : C × P) (j : D × R) (k : C × P) (l : D) (h : k ≠ i) :
    MeasurePreserving (u.trial v a i j k l)
      (((u.treeLaw C P).prod (v.treeLaw D R)).prod (stdGaussian (Space n)))
      (Packing.wrong u v a (decide (k.1 = i.1)) (decide (l = j.1))) :=
  Packing.wrong_law u v a _ _ (u.own_preserving i k h) (v.other_preserving j l)

end Letters.Sender
