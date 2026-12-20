import Six.SyncJoinCov

/-! Initial smoothing for independent senders. Gaussian independence is
needed only relative to the opposite sender's high coordinates. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real
open scoped ENNReal

variable {n m : ℕ} (s : Setup n m)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Space (n+m)} {Z : Ξ → Space (n+m)} {N : Ξ → Space n}
    {k : Fin n → ℝ} {κ u : ℝ}

def displacement := (rootMap (axes n) s.a).comp (fstMap n m)

def beforeKL (μ : Measure Ω) (ν : Measure Ξ) (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m))
    (N : Ξ → Space n) (k : Fin n → ℝ) :=
  initialKL (μ.prod ν) (fstMap n m ∘ X ∘ Prod.fst) (s.displacement ∘ Z ∘ Prod.snd)
    (N ∘ Prod.snd) (s.sideSum X Z) s.P k (fun _ => s.d)

def beforePsi (μ : Measure Ω) (ν : Measure Ξ) (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m))
    (N : Ξ → Space n) (k : Fin n → ℝ) :=
  initialPsi (μ.prod ν) (fstMap n m ∘ X ∘ Prod.fst) (s.displacement ∘ Z ∘ Prod.snd)
    (N ∘ Prod.snd) (s.sideSum X Z) s.P k (fun _ => s.d)

def before (μ : Measure Ω) (ν : Measure Ξ) (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m))
    (N : Ξ → Space n) (k : Fin n → ℝ) :=
  s.beforePsi μ ν X Z N k -
    m*log (s.q+s.d) - s.q/(s.q+s.d)*(highPower (n := n) (m := m) ν Z - m)

theorem power_displacement :
    (∫ z, ‖s.displacement (Z z.2)‖^2 ∂μ.prod ν) = s.power ν Z := by
  rw [integral_fun_snd (fun ω => ‖s.displacement (Z ω)‖^2), probReal_univ, one_smul]
  unfold power
  simp only [offset_stack, stack_sq, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  rfl

theorem before_le (hx : Measurable X) (hz : Measurable Z) (hn : Measurable N)
    (hi : MemLp X 2 μ) (hj : MemLp Z 2 ν)
    (hu : 0 < u) (hκ : 0 ≤ κ) (hk : ∀ i, 0 < k i) (hub : ∀ i, k i ≤ κ)
    (ht : s.t = fun i => k i + 2*u)
    (hw : ν.map (fun ω => (sndMap n m (Z ω), N ω)) =
      (ν.map (sndMap n m ∘ Z)).prod (gaussian (axes n) k))
    (hf : s.beforeKL μ ν X Z N k ≠ ∞) :
    s.before μ ν X Z N k ≤ s.start μ ν X Z + κ*s.power ν Z/u^2 := by
  let L : Ω × Space m → Space n × Space m :=
    fun z => (fstMap n m (X z.1),sndMap n m (X z.1) + √s.q • z.2)
  have hl : Measurable L :=
    (((fstMap n m).continuous.measurable.comp hx).comp measurable_fst).prodMk
      ((((sndMap n m).continuous.measurable.comp hx).comp measurable_fst).add
        (measurable_snd.const_smul (√s.q)))
  have hy : Measurable (s.sideSum X Z) :=
    (((sndMap n m).continuous.measurable.comp hx).comp measurable_fst).add
      ((((sndMap n m).continuous.measurable.comp hz).comp measurable_snd).const_smul (√s.q))
  have hy' : MemLp (s.sideSum X Z) 2 (μ.prod ν) :=
    ((hi.continuousLinearMap_comp (sndMap n m)).comp_measurePreserving
      measurePreserving_fst).add (((hj.continuousLinearMap_comp (sndMap n m)).comp_measurePreserving
        measurePreserving_snd).const_smul (√s.q))
  have hw' := SyncDecouple.source_independent μ ((sndMap n m).continuous.measurable.comp hz)
    hn hl _ hw
  have he := decouple (μ := μ.prod ν)
    (((fstMap n m).continuous.measurable.comp hx).comp measurable_fst)
    ((s.displacement.continuous.measurable.comp hz).comp measurable_snd)
    (hn.comp measurable_snd) hy
    ((hi.continuousLinearMap_comp (fstMap n m)).comp_measurePreserving measurePreserving_fst)
    ((hj.continuousLinearMap_comp s.displacement).comp_measurePreserving measurePreserving_snd) hy'
    hu hκ hk hub (fun i => (s.hp i).le) (fun _ => s.hd) hw' hf
  change s.beforePsi μ ν X Z N k ≤
    heatedPsi (μ.prod ν) (s.summed X Z) (s.sideSum X Z) s.P (fun i => k i+2*u) (fun _ => s.d) +
      κ*(∫ z, ‖s.displacement (Z z.2)‖^2 ∂μ.prod ν)/u^2 at he
  rw [← ht, power_displacement] at he
  unfold before start
  linarith only [he]

end Six.SyncJoin.Setup
