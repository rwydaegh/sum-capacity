import Six.FrameCoupling
import Six.FrameCleanRef
import Six.PilotDeviation
import Six.PilotSeed
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional residual powers in the joint pilot and finite label
experiment. The conditional law concerns the transmitted symbol, so
several messages may represent the same projected word. -/

noncomputable section

namespace Six.FrameConditional

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
open Frames FrameBridge FrameLabel PilotCharge Comparison AngleBridge
open scoped RealInnerProductSpace

section Kernel

variable {Ω Y A I : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {W : Kernel Y A} [IsMarkovKernel W] {K : Kernel (Y × A) I} [IsMarkovKernel K]
    {L : Ω → Y × A} {C : Ω → I} {m : ℕ}

private theorem residual (hL : Measurable L) (hC : Measurable C)
    (hj : μ.map (fun ω => (L ω, C ω)) = (ν ⊗ₘ W) ⊗ₘ K)
    (f : I → Space m) (q : Space m → ℝ) (hq : Measurable q) (hn : ∀ z, 0 ≤ q z)
    (hi : Integrable (fun ω => q (f (C ω) - μ[f ∘ C | MeasurableSpace.comap L inferInstance] ω)) μ) :
    (∫ ω, q (f (C ω) - μ[f ∘ C | MeasurableSpace.comap L inferInstance] ω) ∂μ) =
      ∫ y, ∫ a, ∫ i, q (f i - ∫ b, f b ∂K (y,a)) ∂K (y,a) ∂W y ∂ν := by
  have : Nonempty I := Nonempty.map C (nonempty_of_isProbabilityMeasure μ)
  have he : μ.map L = ν ⊗ₘ W := by
    rw [← Measure.fst_map_prodMk hL hC, hj, Measure.fst_compProd]
  have hc := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hL hC (κ := K) (μ := μ)
    (by rw [hj, he])
  have hf := (measurable_of_finite f).stronglyMeasurable
  have hif : Integrable (f ∘ C) μ := Integrable.of_finite.comp_measurable hC
  have hm := condExp_ae_eq_integral_condDistrib hL hC.aemeasurable hf hif
  let G (z : (Y × A) × I) := q (f z.2 - ∫ b, f b ∂K z.1)
  have hg : Measurable G :=
    hq.comp (((measurable_of_finite f).comp measurable_snd).sub
      ((hf.integral_kernel (κ := K)).measurable.comp measurable_fst))
  have hcomp : (fun ω => q (f (C ω) - μ[f ∘ C | MeasurableSpace.comap L inferInstance] ω)) =ᵐ[μ]
      G ∘ (fun ω => (L ω, C ω)) := by
    filter_upwards [hm, ae_of_ae_map hL.aemeasurable hc] with ω hw hk
    change q (f (C ω) - μ[fun w => f (C w) | MeasurableSpace.comap L inferInstance] ω) = _
    rw [hw, hk]
    rfl
  have hLC := (hL.prodMk hC).aemeasurable (μ := μ)
  have hiG : Integrable G ((ν ⊗ₘ W) ⊗ₘ K) := by
    rw [← hj, integrable_map_measure hg.aestronglyMeasurable hLC]
    exact hi.congr hcomp
  have hinner := ((Measure.integrable_compProd_iff hiG.1).mp hiG).2
  have hnG (z : (Y × A) × I) : ‖G z‖ = G z := Real.norm_of_nonneg (hn _)
  simp_rw [hnG] at hinner
  rw [integral_congr_ae hcomp, Function.comp_def, ← integral_map hLC hg.aestronglyMeasurable, hj,
    Measure.integral_compProd hiG, Measure.integral_compProd hinner]

end Kernel

section Projection

variable {n : ℕ} {ι : Type} [Fintype ι] (a : ι → Space n)

private def axisMap : Space n →ₗ[ℝ] AngleGeometry.V ι where
  toFun z := WithLp.toLp 2 (fun i => ⟪a i, z⟫)
  map_add' x y := by ext; simp [inner_add_right]
  map_smul' c x := by ext; simp [real_inner_smul_right]

variable {x : Word n} (F : Design x) (E : Finset (Fin F.dimV))

private def cost (z : Space F.dimV) := ∑ i ∈ E, ⟪F.basis i, z⟫ ^ 2

private theorem cost_measurable : Measurable (cost F E) := by
  unfold cost
  fun_prop

private theorem cost_nonneg (z : Space F.dimV) : 0 ≤ cost F E z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → x.I}

/-- Project the message residual before computing its power. Conditional
expectation commutes with both projections. -/
private theorem projected (hM : Measurable M) (m : MeasurableSpace Ω)
    (ha : ∀ z, (∑ i ∈ E, ⟪F.basis i, F.part z⟫ ^ 2) = ∑ i, ⟪a i, z⟫ ^ 2) :
    (fun ω => ‖axes x a (M ω) - μ[axes x a ∘ M | m] ω‖ ^ 2) =ᵐ[μ]
      fun ω => cost F E (F.symbol (F.code (M ω)) -
        μ[F.symbol ∘ (F.code ∘ M) | m] ω) := by
  let X := x.X ∘ M
  have hx : Integrable X μ := Integrable.of_finite.comp_measurable hM
  let A := (axisMap a).toContinuousLinearMap
  let B := F.part.toContinuousLinearMap
  have he : F.symbol ∘ (F.code ∘ M) = B ∘ X := funext fun ω => F.signal (M ω)
  rw [he]
  filter_upwards [A.comp_condExp_comm (m := m) hx, B.comp_condExp_comm (m := m) hx] with ω hA hB
  change ‖A (X ω) - μ[A ∘ X | m] ω‖ ^ 2 =
    cost F E (F.symbol (F.code (M ω)) - μ[B ∘ X | m] ω)
  rw [F.signal, ← hA, ← hB]
  change ‖A (X ω) - A (μ[X | m] ω)‖ ^ 2 =
    cost F E (B (X ω) - B (μ[X | m] ω))
  rw [← map_sub, ← map_sub, EuclideanSpace.real_norm_sq_eq]
  exact (ha _).symm

end Projection

section Posterior

open PilotSeed

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x)
    (s : Labels x k F) (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob))

local notation "A" => Fin (Fintype.card (Fin F.count) + 1)

private theorem fiber (E : Finset (Fin F.dimV)) (y : Space F.dimK) :
    (∫ a, ∫ i, cost F E (F.symbol i - ∫ b, F.symbol b ∂postKernel s hp (y,a))
      ∂postKernel s hp (y,a) ∂weightKernel s hw y) = partEnergy x k F s E y := by
  change (∫ a, ∫ i, cost F E (F.symbol i - ∫ b, F.symbol b ∂((s y).post a).dist)
    ∂((s y).post a).dist ∂(s y).weight.dist) = _
  rw [Law.integral_dist, partEnergy]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, Law.integral_dist, Law.integral_dist]
  congr 1
  simp only [cost, HeatBlocks.energy, ShiftLaw.center, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {P Q : Space n →ₗ[ℝ] Space n} {d : Planes.Decomposition P Q}
    {w : ℝ} {j : Bool}

private theorem power (l : Disclosure x d w j) (L : l.experiment.Ω → Space F.dimK × A)
    (hL : Measurable L) (hl : l.experiment.labels = MeasurableSpace.comap L inferInstance)
    (hj : l.experiment.law.map (fun ω => (L ω, F.code (l.experiment.msg ω))) =
      (law x k F ⊗ₘ weightKernel s hw) ⊗ₘ postKernel s hp)
    {ι : Type} [Fintype ι] (a : ι → Space n) (E : Finset (Fin F.dimV))
    (ha : ∀ z, (∑ i ∈ E, ⟪F.basis i, F.part z⟫ ^ 2) = ∑ i, ⟪a i, z⟫ ^ 2) :
    l.residualPower a = ∫ y, partEnergy x k F s E y ∂law x k F := by
  have he := projected a F E (μ := l.experiment.law) l.experiment.msg_meas l.experiment.labels ha
  have hi := (l.residual_integrable a).congr he
  rw [hl] at hi
  refine (integral_congr_ae he).trans ?_
  rw [hl]
  have hc := (measurable_of_finite F.code).comp l.experiment.msg_meas
  refine (residual hL hc hj F.symbol (cost F E) (cost_measurable F E) (cost_nonneg F E)
    hi).trans ?_
  exact integral_congr_ae (ae_of_all _ (fiber x k F s hw hp E))

end Posterior

section Frame

open PilotSeed

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (k : Constants) (v : Reference)

local notation "F" => design d w j x v

variable (s : Labels x k (design d w j x v))
    (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob))

/-- The selected disclosure contains exactly the pilot and a label with
the specified joint law with the transmitted symbol. -/
def Coupled (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) (l : Disclosure x d w j) : Prop :=
  ∃ L : l.experiment.Ω → Space (design d w j x v).dimK × Fin (Fintype.card (Fin (design d w j x v).count) + 1), Measurable L ∧
    l.experiment.labels = MeasurableSpace.comap L inferInstance ∧
    l.experiment.law.map (fun ω => (L ω, (design d w j x v).code (l.experiment.msg ω))) =
      (law x k F ⊗ₘ weightKernel s hw) ⊗ₘ postKernel s hp

theorem exists_coupled (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    ∃ l : Disclosure x d w j, Coupled x d w j k v s hw hp l := by
  obtain ⟨D, hD, hseed⟩ := PilotSeed.exists_draw s hw hp
  obtain ⟨l, K, N, hK, hN, hj, hl⟩ :=
    FrameCoupling.disclosure_code x d w j k v volume D hD
  exact ⟨l, (fun ω => (K ω, N ω)), hK.prodMk hN, hl, hj.trans hseed⟩

/-- Shared high and opposite private axes use the very same disclosure.
Their two costs are the two complementary parts of the posterior variance. -/
theorem residualPower (l : Disclosure x d w j) (h : Coupled x d w j k v s hw hp l) :
    l.residualPower (AngleTerminal.shared d w j) =
      (∫ y, partEnergy x k F s (FrameCleanRef.shared d w j) y ∂law x k F) ∧
    l.residualPower (highAxis d w (!j)) =
      ∫ y, partEnergy x k F s (FrameCleanRef.shared d w j)ᶜ y ∂law x k F := by
  obtain ⟨L, hL, hl, hj⟩ := h
  exact ⟨power x k F s hw hp l L hL hl hj _ _ (FrameCleanRef.shared_sq d w j x v),
    power x k F s hw hp l L hL hl hj _ _ (FrameCleanRef.other_sq d w j x v)⟩

theorem exists_disclosure (hw : Measurable (fun y => (s y).weight.prob))
    (hp : Measurable (fun y a => ((s y).post a).prob)) :
    ∃ l : Disclosure x d w j,
      l.residualPower (AngleTerminal.shared d w j) =
        (∫ y, partEnergy x k F s (FrameCleanRef.shared d w j) y ∂law x k F) ∧
      l.residualPower (highAxis d w (!j)) =
        ∫ y, partEnergy x k F s (FrameCleanRef.shared d w j)ᶜ y ∂law x k F := by
  obtain ⟨l, hl⟩ := exists_coupled x d w j k v s hw hp
  exact ⟨l, residualPower x d w j k v s hw hp l hl⟩

end Frame

end Six.FrameConditional
