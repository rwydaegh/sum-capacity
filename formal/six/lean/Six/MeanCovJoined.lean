import Six.MeanCovBasic
import Six.MeanDegradePartner
import Six.DirectSimMean

/-! The two Gaussian partners do not contribute to the cross
covariance with the high reading. Reindexing the two low blocks
preserves the sum of squares. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real MeanDegrade
  CostLow Finset

variable {a l p c h r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Space c × Space r} {U : Ω → Space h} {v t E : ℝ}

theorem arranged {I : Fin a ≃ Fin c} {K : Fin l ≃ Fin h}
    (hA : ∀ x i, A x i = x (I i)) (hL : ∀ x i, L x i = x (K i))
    (hg : 0 ≤ g) (μ : Measure Ω) (B : Ω → Space c) (D : Ω → Space h) (Y : Ω → Space r) :
    cross μ (fun z => arrange e A L g (B z,D z)) Y =
      g * (cross μ B Y + cross μ D Y) := by
  have ha (z : Ω) (i : Fin a) :
      arrange e A L g (B z,D z) (e (.inl i)) = √g * B z (I i) := by
    rw [← split_left,arrange_split,PiLp.smul_apply,smul_eq_mul,hA]
  have hl (z : Ω) (i : Fin l) :
      arrange e A L g (B z,D z) (e (.inr i)) = √g * D z (K i) := by
    rw [← split_right,arrange_split,PiLp.smul_apply,smul_eq_mul,hL]
  unfold cross
  rw [← Equiv.sum_comp e (fun i => ∑ j, (∫ z, arrange e A L g (B z,D z) i * Y z j ∂μ)^2),
    Fintype.sum_sum_type,← Equiv.sum_comp I (fun i => ∑ j, (∫ z, B z i * Y z j ∂μ)^2),
    ← Equiv.sum_comp K (fun i => ∑ j, (∫ z, D z i * Y z j ∂μ)^2)]
  simp only [ha,hl,mul_assoc (√g),integral_const_mul,mul_pow,sq_sqrt hg,mul_add,mul_sum]

variable [IsProbabilityMeasure μ] (J : Joined μ X U v t E)

theorem cancel_gaussian {B Z : Ω → Space c} {Y : Ω → Space r}
    {ρ : Measure (Space r)} [IsProbabilityMeasure ρ]
    (hp : MeasurePreserving (fun z => (Y z,Z z)) μ (ρ.prod (normal c v)))
    (hb : MemLp B 2 μ) (hy : MemLp Y 2 μ) :
    cross μ (fun z => B z - Z z) Y = cross μ B Y := by
  have hz : MeasurePreserving Z μ (normal c v) := measurePreserving_snd.comp hp
  have hw : MeasurePreserving Y μ ρ := measurePreserving_fst.comp hp
  have hn : DirectSim.Center μ Z := (DirectSim.normal_center c v).pull hz
  have hi := (indepFun_iff_hasLaw_prodMk_prod hw.hasLaw hz.hasLaw).mpr hp.hasLaw
  exact remove hb hy hn.1 (fun i j => indep_zero hn.1 hy hi.symm hn.2 i j)

omit [IsProbabilityMeasure μ] in
theorem cancel_pull {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {F : Ξ → Ω} {B : Ω → Space c}
    {Z : Ξ → Space c} {Y : Ω → Space r} {ρ : Measure (Space r)}
    [IsProbabilityMeasure ρ]
    (hp : MeasurePreserving (fun z => (Y (F z),Z z)) ν (ρ.prod (normal c v)))
    (hf : MeasurePreserving F ν μ) (mb : Measurable B) (my : Measurable Y)
    (hb : MemLp B 2 μ) (hy : MemLp Y 2 μ) :
    cross ν (fun z => B (F z) - Z z) (Y ∘ F) = cross μ B Y :=
  (cancel_gaussian (B := B ∘ F) (Y := Y ∘ F) (Z := Z) hp (hb.comp_measurePreserving hf)
    (hy.comp_measurePreserving hf)).trans (pull hf mb my)

omit [IsProbabilityMeasure μ] in
theorem first_law [IsProbabilityMeasure (μ.map X)] :
    MeasurePreserving (fun z => ((X z.1.1).2,z.2)) J.law
      ((μ.map X).snd.prod (normal c v)) :=
  (measurePreserving_fst (μ := (μ.map X).snd.prod (normal c v)) (ν := normal h t)).comp
    J.product

theorem second_law [IsProbabilityMeasure (μ.map X)] :
    MeasurePreserving (fun z => ((X z.1.1).2,z.1.2)) J.law
      ((μ.map X).snd.prod (normal h t)) :=
  ((measurePreserving_fst (μ := (μ.map X).snd) (ν := normal c v)).prod
    (MeasurePreserving.id (normal h t))).comp J.product

set_option maxHeartbeats 550000 in
theorem joined {I : Fin a ≃ Fin c} {K : Fin l ≃ Fin h}
    (hA : ∀ x i, A x i = x (I i)) (hL : ∀ x i, L x i = x (K i))
    (hg : 0 ≤ g) (hx : Measurable X) (hu : Measurable U)
    (hi : MemLp X 2 μ) (hj : MemLp U 2 μ) :
    cross J.law (diff e A L g X U) (warm X) =
      g * (cross μ (Prod.fst ∘ X) (Prod.snd ∘ X) + cross μ U (Prod.snd ∘ X)) := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have he := cancel_pull (B := Prod.fst ∘ X) (Y := Prod.snd ∘ X) (Z := Prod.snd)
    (first_law J) J.original hx.fst hx.snd hi.fst hi.snd
  have hf := cancel_pull (B := U) (Y := Prod.snd ∘ X) (Z := fun z => z.1.2)
    (second_law J) J.original hu hx.snd hj hi.snd
  exact (arranged e A L g hA hL hg J.law (fun z => (X z.1.1).1 - z.2)
    (fun z => U z.1.1 - z.1.2) (fun z => (X z.1.1).2)).trans
      (congrArg (g * ·) (congrArg₂ (· + ·) he hf))

end Six.MeanCov
