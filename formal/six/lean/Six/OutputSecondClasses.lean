import Six.OutputSecondPosterior
import Six.OutputSecondTable
import Six.OutputSecondDraw
import Six.EntranceRealGather


import Six.FineBlockDisintegrate

/-! Disintegration of a finite signal with independent Gaussian noise,
given a possibly continuous observation. Extra variables in that
observation may select the same posterior class. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel Letters.Entropy MeasureTheory ProbabilityTheory InformationTheory
  GaussianInputs FineBlock
open scoped ENNReal ProbabilityTheory

variable {Ω U ι : Type} [MeasurableSpace Ω] [MeasurableSpace U] [Fintype ι]
    {m : ℕ} (X : ι → Space m) (p : U → Law ι) {L : Ω → U}
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def displacement (u : U) := ∑ i, (p u).prob i • X i

theorem displacement_meas (hp : Measurable (fun u => (p u).prob)) :
    Measurable (displacement X p) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hp).smul measurable_const

theorem displacement_mem (hp : Measurable (fun u => (p u).prob)) (hl : Measurable L) :
    MemLp (displacement X p ∘ L) 2 μ := by
  refine MemLp.of_bound ((displacement_meas X p hp).comp hl).aestronglyMeasurable
    ‖X‖ (ae_of_all _ fun z => ?_)
  let q := p (L z)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, q.prob j * ‖X‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Real.norm_of_nonneg (q.nonneg j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) (q.nonneg j)
    _ = _ := by rw [← Finset.sum_mul,q.total,one_mul]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {I : Ω → ι}
    {Z Y : Ω → Space m} {g : ℝ} (K : Kernel U ι) [IsMarkovKernel K]
    {D : U → Space m}

theorem noisy_classes (hl : Measurable L) (hy : Measurable Y) (hd : Measurable D)
    (hj : μ.map (fun ω => ((L ω,I ω),Z ω)) = ((μ.map L) ⊗ₘ K).prod (normal m g))
    (hi : Measurable I) (hz : Measurable Z)
    (he : ∀ ω, Y ω = X (I ω) + Z ω) :
    ∀ᵐ u ∂μ.map L, condDistrib (fun ω => Y ω + -D (L ω)) L μ u =
      ((K u).prod (normal m g)).map (classRead X D u) := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  let R := Kernel.const Unit ((μ.map L) ⊗ₘ K)
  have hc : IsMarkovKernel (classLaw X D K g) :=
    Kernel.IsMarkovKernel.map _ (classRead_meas X hd)
  have hh := heated_split X R hd g () (μ.map L) K (Kernel.const_apply _ _)
  rw [heated_eq,show R () = (μ.map L) ⊗ₘ K from Kernel.const_apply _ _,← hj,
    Measure.map_map (residual_meas X hd) ((hl.prodMk hi).prodMk hz)] at hh
  have heq : (fun ω => (L ω,Y ω + -D (L ω))) =
      FineBlock.residual X D ∘ (fun ω => ((L ω,I ω),Z ω)) := by
    funext ω
    simp only [Function.comp_apply,FineBlock.residual,he]
    exact Prod.ext rfl (by dsimp; abel)
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hl
    (hy.add (hd.comp hl).neg) (κ := classLaw X D K g) (μ := μ) ((congrArg (Measure.map · μ) heq).trans hh)
  filter_upwards [h] with u hu
  exact hu.trans (classLaw_eq X hd K g u)

end Six.OutputSecond

namespace Six.OutputSecond
open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory InformationTheory Comparison
  PilotCharge ResidualPair EntranceReal.Pilots GaussianInputs FineBlock
open scoped ENNReal ProbabilityTheory

variable {n m : ℕ} (x : Word n) (k : Constants)
    (F : Design x) (s : Labels x k F)
    (hs : Measurable (fun z => (s z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : Ω → U} {Y Z : Ω → Space F.dimV}
    {I : Ω → Fin F.count} {T : U → Tag x F}

local notation "K" => PilotSeed.postKernel s hp

theorem noisy_tag (ht : Measurable T) (hl : Measurable L) (hy : Measurable Y)
    (hi : Measurable I) (hz : Measurable Z)
    (hj : μ.map (fun ω => ((L ω,I ω),Z ω)) =
      ((μ.map L) ⊗ₘ (K).comap T ht).prod (stdGaussian (Space F.dimV)))
    (he : ∀ ω, Y ω = F.symbol (I ω) + Z ω)
    (ho : MeasurePreserving T (μ.map L) (tagLaw x k F s hs))
    (hy' : MemLp Y 2 μ) (hk : conditionalKL μ Y L 1 ≠ ∞) :
    conditionalH μ Y L 1 = ∫ y, postH x k F s y ∂law x k F := by
  let p := fun z : U => (s (T z).1).post (T z).2
  have hm : Measurable (fun z => (p z).prob) := (tag_measurable x k F s hp).comp ht
  have hd := displacement_meas F.symbol p hm
  have hd' := displacement_mem F.symbol p μ hm hl
  refine clean_posterior x k F s hs hp μ hl hy hd.neg hy' hd'.neg hk ho ?_
  have hn : stdGaussian (Space F.dimV) = normal F.dimV 1 := by simp [normal]
  rw [hn] at hj
  have hc := noisy_classes F.symbol μ ((K).comap T ht) hl hy hd hj hi hz he
  filter_upwards [hc] with z hz'
  exact hz'.trans (Noisy.law_index (tagged x k F s (T z)) 1).map_eq

variable {i j : ℕ} (V : Fin i → Space m) (W : Fin j → Space m) (a : ℝ)

def superpose (z : Fin i × Fin j) := V z.1 + a • W z.2

theorem centered_sum (p₁ : Law (Fin i)) (p₂ : Law (Fin j)) (b : ℝ) :
    let X := superpose V W a
    let P := mix p₁ p₂
    let u := ∑ z, P.prob z • X z
    ((P.dist).prod (normal m b)).map (fun z => X z.1 - u + z.2) =
      ((word p₁ V).join (word p₂ W) a).law b := by
  intro X P u
  have hm : u = (∑ i, p₁.prob i • V i) + a • (∑ j, p₂.prob j • W j) := by
    unfold u P X superpose
    rw [Fintype.sum_prod_type]
    simp only [ShiftLaw.mix, mul_smul, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.sum_smul, p₂.total, p₁.total, one_smul, smul_comm _ a]
  have h := (Noisy.law_index ((word p₁ V).join (word p₂ W) a) b).map_eq
  refine Eq.trans ?_ h
  change _ = (P.dist.prod (normal m b)).map
    (fun z => center p₁ V z.1.1 + a • center p₂ W z.1.2 + z.2)
  congr 1
  funext z
  rw [hm, center, center, smul_sub]
  unfold X superpose
  abel

end Six.OutputSecond
