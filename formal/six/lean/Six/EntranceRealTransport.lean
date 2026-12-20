import Six.EntranceRealRows
import Six.FineBlockCoupling

/-! Conditional transport with the two different noise variances.
We keep the exact cost in whitened coordinates, so the two blocks
are charged against a single divergence. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory InformationTheory HeatBlocks Letters Letters.Channel Letters.Entropy
  Comparison Comparison.TwoRows Finset Set Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    (k : Constants) (v : Reference) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

def posterior : Kernel Ω ι where
  toFun w := (a.p w).dist
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Law.dist, Measure.sum_apply _ hA, smul_apply, smul_eq_mul, tsum_fintype]
    exact Finset.measurable_fun_sum _ fun z _ =>
      ((measurable_pi_apply z).comp a.hp).ennreal_ofReal.mul measurable_const

instance posterior_markov : IsMarkovKernel a.posterior where
  isProbabilityMeasure w := inferInstanceAs (IsProbabilityMeasure (a.p w).dist)

def read (T : κ → ℝ) (z : Ω × (ι × Space n)) :=
  a.X z.1 z.2.1 + rootMap a.e T z.2.2

theorem read_meas (T : κ → ℝ) : Measurable (a.read T) := by
  have hm : Measurable (fun w => ∑ j, (a.q w).prob j • a.x j) :=
    Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp a.hq).smul measurable_const
  exact (((measurable_of_finite a.x).comp measurable_snd.fst).sub
    (hm.comp measurable_fst)).add ((rootMap a.e T).continuous.measurable.comp measurable_snd.snd)

def experiment (T : κ → ℝ) :=
  (Kernel.id.prod (a.posterior.prod (Kernel.const Ω (stdGaussian (Space n))))).map (a.read T)

instance experiment_markov (T : κ → ℝ) : IsMarkovKernel (a.experiment T) :=
  Kernel.IsMarkovKernel.map _ (a.read_meas T)

theorem experiment_eq (T : κ → ℝ) (w : Ω) :
    a.experiment T w = law a.e (a.p w) (a.X w) T := by
  rw [experiment, Kernel.map_apply _ (a.read_meas T), Kernel.prod_apply,
    Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (a.read_meas T) measurable_prodMk_left]
  rfl

def reference (u : ℝ) (i : κ) := a.Q v i + a.S k v b u i

def distance (u : ℝ) (z : Space n × Space n) :=
  ‖inverseRoot a.e (a.reference k v b u) (z.1-z.2)‖^2

/-- A single measurable kernel couples the Gaussian replacement to
the original residual in every fiber of the enlarged label. -/
structure Plan (u : ℝ) where
  K : Kernel Ω (Space n × Space n)
  prob : IsMarkovKernel K
  first : ∀ w, (K w).map Prod.fst = a.experiment (a.S k v b u) w
  second : ∀ w, (K w).map Prod.snd = HeatBlocks.gaussian a.e (a.reference k v b u)

attribute [instance] Plan.prob

include m hv hg in
theorem transport (hu : u ∈ Icc b.ell 1) :
    ∃ c : Plan a k v b u, Integrable (fun z => a.distance k v b u z.2) (a.μ ⊗ₘ c.K) ∧
      (∫ z, a.distance k v b u z.2 ∂a.μ ⊗ₘ c.K) ≤ a.divergence k v b u := by
  let := a.prob
  let T := a.S k v b u
  let B := a.reference k v b u
  have ht := a.pos k v b m hv hg hu
  have hb (i : κ) : 0 < B i := add_pos_of_nonneg_of_pos (a.offset_nonneg v hv i) (ht i)
  let L : Space n ≃L[ℝ] Space n := ContinuousLinearEquiv.equivOfInverse
    (rootMap a.e B) (inverseRoot a.e B) (inv_rootMap a.e B hb) (rootMap_inv a.e B hb)
  obtain ⟨K,hK,h₁,h₂,hcost⟩ := VectorTransport.covariance L (a.experiment T)
  let c : Plan a k v b u := ⟨K,hK,h₁,h₂⟩
  have hm : Measurable (fun z : Ω × (Space n × Space n) => a.distance k v b u z.2) := by
    unfold distance
    fun_prop
  have hn : ∀ᵐ z ∂a.μ ⊗ₘ K, 0 ≤ a.distance k v b u z.2 :=
    ae_of_all _ fun _ => sq_nonneg _
  have hh : (∫⁻ z, ENNReal.ofReal (a.distance k v b u z.2) ∂a.μ ⊗ₘ K) ≤
      ENNReal.ofReal (a.divergence k v b u) := by
    unfold divergence cost
    rw [Measure.lintegral_compProd hm.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal (a.regular v T)
        (ae_of_all _ fun w => D_nonneg _ _ _ _ _ ht hb)]
    refine lintegral_mono fun w => (hcost w).trans ?_
    change 2 * klDiv (a.experiment T w) (HeatBlocks.gaussian a.e B) ≤ _
    unfold B reference T
    rw [experiment_eq,D_kl _ _ _ _ _ ht hb]
    have he (d : ℝ) : 2 * ENNReal.ofReal (d/2) = ENNReal.ofReal d := by
      calc
        _ = ENNReal.ofReal (2*(d/2)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        _ = _ := by ring_nf
    exact (he _).le
  have hi : Integrable (fun z => a.distance k v b u z.2) (a.μ ⊗ₘ K) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hh ENNReal.ofReal_lt_top)⟩
  refine ⟨c,hi,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (a.divergence_nonneg k v b m hv hg hu)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi hn).trans_le hh)

end Six.EntranceReal.Classes
