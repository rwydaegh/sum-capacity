import Six.PilotCharge
import Mathlib.Probability.Kernel.Representation

/-! A single independent uniform seed realizes the chosen label given
the pilot and the transmitted letter. Its joint law retains the actual
letter, including when several message indices give the same letter. -/

noncomputable section

namespace Six.PilotSeed

open Letters Letters.Channel Letters.Entropy
open Six.Label Six.Comparison Six.PilotCharge
open MeasureTheory ProbabilityTheory Finset

private theorem measurable_law {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [Fintype A] (p : Ω → Law A) (hp : Measurable (fun y => (p y).prob)) :
    Measurable (fun y => (p y).dist) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Law.dist, Measure.sum_apply _ hs, smul_apply, smul_eq_mul, tsum_fintype]
  exact Finset.measurable_fun_sum _ fun a _ =>
    ((measurable_pi_apply a).comp hp).ennreal_ofReal.mul measurable_const

variable {n : ℕ} {x : Word n} {k : Constants} {F : Design x}
    (s : Labels x k F) (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob))

local notation "A" => Fin (Fintype.card (Fin F.count) + 1)

def weightKernel (hw : Measurable (fun y => (s y).weight.prob)) :
    Kernel (Space F.dimK) A where
  toFun y := (s y).weight.dist
  measurable' := measurable_law (fun y => (s y).weight) hw

instance weight_markov : IsMarkovKernel (weightKernel s hw) where
  isProbabilityMeasure y := inferInstanceAs (IsProbabilityMeasure (s y).weight.dist)

def postKernel (hp : Measurable (fun y a => ((s y).post a).prob)) :
    Kernel (Space F.dimK × A) (Fin F.count) where
  toFun z := ((s z.1).post z.2).dist
  measurable' := measurable_from_prod_countable_left fun a =>
    measurable_law (fun y => (s y).post a) ((measurable_pi_apply a).comp hp)

instance post_markov : IsMarkovKernel (postKernel s hp) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure ((s z.1).post z.2).dist)

open Letters.InformationDerivative
open scoped ENNReal

private theorem lintegral_dist {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (p : Law I) (g : I → ℝ≥0∞) :
    (∫⁻ i, g i ∂p.dist) = ∑ i, ENNReal.ofReal (p.prob i) * g i := by
  simp only [Law.dist, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    tsum_fintype, smul_eq_mul]

section Pilot

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    (p : Law I) (z : I → Space n) (c : I → C)

private theorem component (i : I) (g : Space n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, ENNReal.ofReal (atom p z i y) * g y) =
      ENNReal.ofReal (p.prob i) * ∫⁻ w, g (z i + w) ∂stdGaussian (Space n) := by
  have hm : Measurable (fun w => g (z i + w)) := hg.comp (measurable_const.add measurable_id)
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal hm,
    ← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (atom p z i y) * g y) (z i)]
  simp only [GaussianBlock.atom_eq, add_sub_cancel_left, ENNReal.ofReal_mul (p.nonneg i),
    mul_assoc, Pi.mul_apply]
  exact lintegral_const_mul _ ((GaussianList.continuous_pdf 1).measurable.ennreal_ofReal.mul hm)

private theorem prior_eval (y : Space n) (g : C → ℝ≥0∞) :
    ENNReal.ofReal (pdf p z y) *
      (∑ j, ENNReal.ofReal ((pilotPrior p z c y).prob j) * g j) =
    ∑ i, ENNReal.ofReal (atom p z i y) * g (c i) := by
  have h (j : C) (i : I) (_ : i ∈ univ) : 0 ≤ if c i = j then atom p z i y else 0 := by
    split
    · exact atom_nonneg _ _ _ _
    · exact le_rfl
  simp only [mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (pdf_pos p z y).le,
    pilotPrior_joint, ENNReal.ofReal_sum_of_nonneg (h _), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (c i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Disintegrate a test of the pilot and a possibly non-injective
function of the transmitted index. -/
private theorem pilot_test (g : Space n → C → ℝ≥0∞) (hg : ∀ j, Measurable (fun y => g y j)) :
    (∑ i, ENNReal.ofReal (p.prob i) *
      ∫⁻ w, g (z i + w) (c i) ∂stdGaussian (Space n)) =
    ∫⁻ y, ∑ j, ENNReal.ofReal ((pilotPrior p z c y).prob j) * g y j ∂output p z := by
  have ha (i : I) : Measurable (atom p z i) := by
    apply Continuous.measurable
    unfold atom Score.component
    fun_prop
  have hd : Measurable (pdf p z) := Finset.measurable_fun_sum _ fun i _ => ha i
  have hm : Measurable (fun y => ∑ j, ENNReal.ofReal ((pilotPrior p z c y).prob j) * g y j) :=
    Finset.measurable_fun_sum _ fun j _ =>
      ((measurable_pi_apply j).comp (pilotPrior_continuous p z c).measurable).ennreal_ofReal.mul (hg j)
  rw [InformationDerivative.output, Empirical.output, lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hm]
  simp only [Pi.mul_apply, prior_eval]
  erw [lintegral_finsetSum _ (fun i _ => (ha i).ennreal_ofReal.mul (hg (c i)))]
  exact sum_congr rfl fun i _ => (component p z i _ (hg (c i))).symm

end Pilot

private theorem reorder (y : Space F.dimK) (f : A → Fin F.count → ℝ≥0∞) :
    (∑ i, ENNReal.ofReal ((prior x k F y).prob i) *
      ∫⁻ a, f a i ∂((s y).draw i).dist) =
    ∫⁻ a, ∫⁻ i, f a i ∂postKernel s hp (y, a) ∂weightKernel s hw y := by
  change _ = ∫⁻ a, ∫⁻ i, f a i ∂((s y).post a).dist ∂(s y).weight.dist
  simp only [lintegral_dist, mul_sum, ← mul_assoc,
    ← ENNReal.ofReal_mul ((prior x k F y).nonneg _), (s y).draw_joint,
    ENNReal.ofReal_mul ((s y).weight.nonneg _)]
  exact sum_comm

/-- Draw the label from the pilot, the message and a single independent
uniform variable. The remaining letter keeps its posterior distribution
conditional on the pilot and the drawn label. -/
theorem exists_draw (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    ∃ D : x.I × Space F.dimK × unitInterval → A, Measurable D ∧
      (x.p.dist.prod ((stdGaussian (Space F.dimK)).prod volume)).map
        (fun z => let y := (Real.sqrt k.θ)⁻¹ • F.pilot (x.X z.1) + z.2.1
                  ((y, D (z.1, y, z.2.2)), F.code z.1)) =
      (law x k F ⊗ₘ weightKernel s hw) ⊗ₘ postKernel s hp := by
  have hprior : Measurable (fun y => (prior x k F y).prob) :=
    (pilotPrior_continuous x.p (centers x k F) F.code).measurable
  let K := drawKernel s hprior hw hp
  obtain ⟨d, hd, he⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  let D : x.I × Space F.dimK × unitInterval → A := fun z => d (z.2.1, F.code z.1) z.2.2
  have hD : Measurable D :=
    hd.comp ((measurable_snd.fst.prodMk ((measurable_of_finite F.code).comp
      measurable_fst)).prodMk measurable_snd.snd)
  let Y : x.I × Space F.dimK × unitInterval → Space F.dimK :=
    fun z => centers x k F z.1 + z.2.1
  let L : x.I × Space F.dimK × unitInterval → (Space F.dimK × A) × Fin F.count :=
    fun z => ((Y z, D (z.1, Y z, z.2.2)), F.code z.1)
  have hY : Measurable Y :=
    ((measurable_of_finite (centers x k F)).comp measurable_fst).add measurable_snd.fst
  have hL : Measurable L :=
    (hY.prodMk (hD.comp (measurable_fst.prodMk (hY.prodMk measurable_snd.snd)))).prodMk
      ((measurable_of_finite F.code).comp measurable_fst)
  refine ⟨D, hD, ?_⟩
  change (x.p.dist.prod ((stdGaussian (Space F.dimK)).prod volume)).map L = _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let g (y : Space F.dimK) (i : Fin F.count) := ∫⁻ a, f ((y, a), i) ∂((s y).draw i).dist
  have hg (i : Fin F.count) : Measurable (fun y => g y i) := by
    have hm : Measurable (fun z : (Space F.dimK × Fin F.count) × A =>
        f ((z.1.1,z.2),z.1.2)) :=
      hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    exact (hm.lintegral_kernel_prod_right' (κ := K)).comp
      (measurable_id.prodMk (measurable_const (a := i)))
  have hdg (i : x.I) (w : Space F.dimK) :
      (∫⁻ r : unitInterval, f (L (i, w, r))) = g (centers x k F i + w) (F.code i) := by
    let y := centers x k F i + w
    change (∫⁻ r : unitInterval, f ((y, d (y, F.code i) r), F.code i)) =
      ∫⁻ a, f ((y,a), F.code i) ∂K (y, F.code i)
    rw [← he, lintegral_map (measurable_of_finite _) hd.of_uncurry_left]
  have ht : Measurable (fun z => f (L z)) := hf.comp hL
  rw [lintegral_map hf hL, lintegral_prod _ ht.aemeasurable, lintegral_dist,
    Measure.lintegral_compProd hf,
    Measure.lintegral_compProd (hf.lintegral_kernel_prod_right' (κ := postKernel s hp))]
  refine Eq.trans ?_ ((pilot_test x.p (centers x k F) F.code g hg).trans ?_)
  · refine sum_congr rfl fun i _ => congrArg (ENNReal.ofReal (x.p.prob i) * ·) ?_
    have hti : Measurable (fun z => f (L (i,z))) := ht.comp measurable_prodMk_left
    rw [lintegral_prod _ hti.aemeasurable]
    exact lintegral_congr (hdg i)
  · exact lintegral_congr fun y => reorder s hw hp y (fun a i => f ((y, a), i))

end Six.PilotSeed
