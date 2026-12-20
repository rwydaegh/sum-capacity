import Six.NoisyLaw
import Six.LowConditional

/-! Signed superposition in the low-coordinate replacement. The
complement is retained throughout. The only fresh noise appears in
the new pilot. All KL quantities in this module are in ordinary nats. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real HeatShift
open scoped ENNReal

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x y : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (a : ℝ) {g p q θ T : ℝ}

local notation "m" => Fintype.card A
local notation "l" => Fintype.card (Aᶜ : Finset κ)
local notation "L" => FrameLabel.project e A
local notation "W" => FrameLabel.project e Aᶜ
local notation "M" => Measure.prod (y.law 1) x.p.dist

omit [DecidableEq κ] in
theorem isotropic (g : ℝ) :
    HeatBlocks.law e x.p x.X (fun _ => g) = x.law g := by
  let h : MeasurePreserving (fun z : Space n => √g • z) (stdGaussian (Space n)) (normal n g) :=
    ⟨measurable_id.const_smul (√g),rfl⟩
  have he := (Noisy.law_index x g).comp ((MeasurePreserving.id x.p.dist).prod h)
  refine Eq.trans ?_ he.map_eq
  unfold HeatBlocks.law
  congr 1
  funext z
  exact congrArg (x.X z.1 + ·) (FineRotation.diag_const e (√g) z.2)

theorem clean_joint (g : ℝ) :
    LowConditional.joint e x.p x.X A (fun _ => g) =
      (x.law g).map (fun z => (W z,L z)) := by
  rw [LowConditional.joint,isotropic]
  rfl

def high (z : Space l × x.I) := W (x.X z.2) + a • z.1

def measured (z : Space n × x.I) := high x e A a (W z.1,z.2)

theorem high_measurable : Measurable (high x e A a) :=
  ((measurable_of_finite (fun i => W (x.X i))).comp measurable_snd).add
    (measurable_fst.const_smul a)

theorem measured_measurable : Measurable (measured x e A a) :=
  (high_measurable x e A a).comp
    ((((W).continuous_of_finiteDimensional).measurable.comp measurable_fst).prodMk measurable_snd)

def pilot (θ : ℝ) :=
  observation M ((L ∘ x.X) ∘ Prod.snd) (measured x e A a) (normal m θ)

def pilotKL (p θ : ℝ) :=
  klDiv (pilot x y e A a θ) ((normal m (p+θ)).prod ((M).map (measured x e A a)))

theorem receiver_joint (ha : a^2 = g) :
    (M).map (fun z => (measured x e A a z,L (x.X z.2) + a • L z.1)) =
      LowConditional.joint e (x.join y a).p (x.join y a).X A (fun _ => g) := by
  have he : MeasurePreserving (fun z : Space n × x.I => x.X z.2 + a • z.1) M
      ((x.join y a).law g) := (Noisy.interferer x y ha).comp Measure.measurePreserving_swap
  have hm : Measurable (fun z => (W z,L z)) := (LowAxes.split e A).measurable
  rw [clean_joint,← he.map_eq, Measure.map_map hm he.measurable]
  congr 1
  funext z
  simp only [Function.comp_apply, measured, high, map_add, map_smul]

theorem pilot_bound (ha : a^2 = g) (hq : 0 < q) (hp : 0 ≤ p) (hθ : g*q < θ)
    (hT : 0 ≤ T)
    (hc : CostLow.divergence (LowConditional.joint e y.p y.X A (fun _ => 1)) q ≤
      ENNReal.ofReal (T/2)) :
    pilotKL x y e A a p θ ≤
      CostLow.divergence (LowConditional.joint e (x.join y a).p (x.join y a).X A
        (fun _ => g)) (p+g*q) + ENNReal.ofReal (g*q*(T/2)/(θ-g*q)) := by
  have hw := (W).continuous_of_finiteDimensional.measurable
  have hz := (L).continuous_of_finiteDimensional.measurable
  have hx : Measurable (L ∘ x.X) := measurable_of_finite _
  rw [CostLow.divergence, clean_joint, Measure.fst_map_prodMk hw hz] at hc
  have h := NoisyConditional.remove_low (y.law 1) x.p.dist hw hz hx
    (high_measurable x e A a) ha hq hp hθ (div_nonneg hT zero_le_two) hc
  refine h.trans_eq (congrArg (· + _) ?_)
  rw [CostLow.divergence,← receiver_joint x y e A a ha]
  have hm := measured_measurable x e A a
  have hn : Measurable (fun z : Space n × x.I => L (x.X z.2) + a • L z.1) := (hx.comp (measurable_snd (α := Space n))).add
    ((hz.comp measurable_fst).const_smul a)
  let : IsProbabilityMeasure ((M).map (measured x e A a)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((M).map (fun z => (measured x e A a z,L (x.X z.2) + a • L z.1))) :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hn).aemeasurable).mpr inferInstance
  rw [Measure.fst_map_prodMk hm hn, ← HeatShift.swap _ (((M).map (measured x e A a)).prod
    (normal m (p+g*q))), Measure.prod_swap, Measure.map_map measurable_swap (hm.prodMk hn)]
  rfl

end Six.OutputSecond
