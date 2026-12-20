import Letters.PackingDensity
import Letters.PackingLLN

/-! Simultaneous tests for a true candidate and finitely many alternatives.
Rates and thresholds are in ordinary nats per repeated block. A rate of
zero disables the corresponding test. -/
noncomputable section

namespace Letters.Packing
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace Tests

variable {Ω I : Type*} [MeasurableSpace Ω] (L : I → Ω → ℝ) (r : I → ℝ) (δ : ℝ)

/-- The miss event for one threshold on the sum of log likelihoods. -/
def reject (m : ℕ) (i : I) : Set (Fin m → Ω) :=
  if 0 < r i then {x | (∑ j, L i (x j)) < (m:ℝ) * (r i + δ)} else ∅

def accept (m : ℕ) : Set (Fin m → Ω) := (⋃ i, reject L r δ m i)ᶜ

theorem measurableSet_accept [Fintype I] (m : ℕ) (hm : ∀ i, Measurable (L i)) :
    MeasurableSet (accept L r δ m) := by
  refine (MeasurableSet.iUnion fun i => ?_).compl
  unfold reject
  split
  · exact measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (hm i).comp (measurable_pi_apply j)) measurable_const
  · exact MeasurableSet.empty

/-- No independence between different tests on the same sample is needed. -/
theorem miss [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (L i)) (hi : ∀ i, Integrable (L i) μ)
    (h : ∀ i, 0 < r i → r i + δ < ∫ x, L i x ∂μ) :
    Tendsto (fun m => (Measure.pi (fun _ : Fin m => μ)).real (accept L r δ m)ᶜ)
      atTop (𝓝 0) := by
  let P (m : ℕ) := Measure.pi (fun _ : Fin m => μ)
  have ht (i : I) : Tendsto (fun m => (P m).real (reject L r δ m i)) atTop (𝓝 0) := by
    by_cases hpos : 0 < r i
    · simp only [reject,ite_eq_left hpos]
      exact PackingLLN.lower (hm i) (hi i) (h i hpos)
    · simp only [reject,ite_eq_right hpos,measureReal_empty]
      exact tendsto_const_nhds
  have hs : Tendsto (fun m => ∑ i, (P m).real (reject L r δ m i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => ht i)
  refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) hs
  rw [accept,compl_compl]
  exact measureReal_iUnion_fintype_le _

/-- One alternative suffices for the bound on a wrong candidate. The
first exponential moment of its log likelihood ratio tensorizes exactly. -/
theorem false_accept {ν : Measure Ω} [IsProbabilityMeasure ν]
    (m : ℕ) (i : I) (hpos : 0 < r i) (h : (∫ x, exp (L i x) ∂ν) = 1) :
    (Measure.pi (fun _ : Fin m => ν)).real (accept L r δ m) ≤
      exp (-(m:ℝ) * (r i + δ)) := by
  let P := Measure.pi (fun _ : Fin m => ν)
  let F (x : Fin m → Ω) := ∏ j, exp (L i (x j))
  let t := (m:ℝ) * (r i + δ)
  have he : (∫ x, F x ∂P) = 1 := by
    unfold F P
    rw [integral_fintype_prod_eq_pow (fun x => exp (L i x)),h,one_pow]
  have hi : Integrable F P := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  have hu : accept L r δ m ⊆ {x | exp t ≤ F x} := by
    intro x hx
    have hh : x ∉ reject L r δ m i := fun h' => hx (mem_iUnion.mpr ⟨i,h'⟩)
    rw [reject,ite_eq_left hpos] at hh
    change exp t ≤ ∏ j, exp (L i (x j))
    rw [← exp_sum,exp_le_exp]
    exact le_of_not_gt hh
  have hn : 0 ≤ᵐ[P] F := ae_of_all _ fun x =>
    Finset.prod_nonneg fun _ _ => (exp_pos _).le
  have hb := mul_meas_ge_le_integral_of_nonneg hn hi (exp t)
  rw [he] at hb
  refine (measureReal_mono hu).trans ?_
  rw [neg_mul,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact hb

end Tests

variable {n : ℕ} (u v : Sender n) (a : ℝ) (r : Bool → Bool → ℝ) (δ : ℝ)

/-- The four positions indicate whether each common index matches the
transmitted one. All enabled tests see the same candidate and output. -/
def accept (m : ℕ) : Set (Fin m → Sample u v) :=
  Tests.accept (fun i : Bool × Bool => logRatio u v a i.1 i.2)
    (fun i => r i.1 i.2) δ m

theorem measurableSet_accept (m : ℕ) : MeasurableSet (accept u v a r δ m) :=
  Tests.measurableSet_accept (fun i : Bool × Bool => logRatio u v a i.1 i.2)
    (fun i => r i.1 i.2) δ m fun i => measurable_logRatio u v a i.1 i.2

theorem mem_accept {m : ℕ} {x : Fin m → Sample u v} :
    x ∈ accept u v a r δ m ↔
      ∀ s t, 0 < r s t → m * (r s t + δ) ≤ ∑ j, logRatio u v a s t (x j) := by
  constructor
  · intro hx s t hp
    have hh : x ∉ Tests.reject (fun i : Bool × Bool => logRatio u v a i.1 i.2)
        (fun i => r i.1 i.2) δ m (s,t) := fun h => hx (mem_iUnion.mpr ⟨(s,t),h⟩)
    simp only [Tests.reject,ite_eq_left hp,mem_ofPred_eq,not_lt] at hh
    exact hh
  · intro h hx
    obtain ⟨⟨s,t⟩,hh⟩ := mem_iUnion.mp hx
    by_cases hp : 0 < r s t
    · simp only [Tests.reject,ite_eq_left hp,mem_ofPred_eq] at hh
      exact (h s t hp).not_gt hh
    · simp only [Tests.reject,ite_eq_right hp,notMem_empty] at hh

/-- Under the true law, strict slack at every active row drives the
probability of a missed candidate to zero. -/
theorem miss (h : ∀ s t, 0 < r s t → r s t + δ < u.output v a s t - v.residual a) :
    Tendsto (fun m => (Measure.pi (fun _ : Fin m => truth u v a)).real (accept u v a r δ m)ᶜ)
      atTop (𝓝 0) := by
  refine Tests.miss (fun i : Bool × Bool => logRatio u v a i.1 i.2)
    (fun i => r i.1 i.2) δ (fun i => measurable_logRatio u v a i.1 i.2)
      (fun i => integrable_logRatio u v a i.1 i.2) ?_
  intro i hi
  rw [integral_logRatio]
  exact h i.1 i.2 hi

/-- Under any competing law, the matching likelihood test alone gives
the required exponential bound on passing all four tests. -/
theorem false_accept (m : ℕ) (s t : Bool) (h : 0 < r s t) :
    (Measure.pi (fun _ : Fin m => wrong u v a s t)).real (accept u v a r δ m) ≤
      exp (-(m:ℝ) * (r s t + δ)) :=
  Tests.false_accept (fun i : Bool × Bool => logRatio u v a i.1 i.2)
    (fun i => r i.1 i.2) δ m (s,t) h (integral_exp_logRatio u v a s t)


end Letters.Packing
