import Six.OutputSecondObservation
import Six.OutputSecondContinue

/-! A coordinate change of both observations in the low replacement.
The first observation remains the actual direct pilot marginal.
The second is split into the rest of the output and the A reading. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω U V W D : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] [MeasurableSpace D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → W} {Y : Ω → D} (s : Measure (U × V)) [IsProbabilityMeasure s]
    (G : U ≃ᵐ W) (F : V ≃ᵐ D)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure s] in
theorem right_law (hl : Measurable L) (hy : Measurable Y)
    (hj : s.map (G.prodCongr F) = μ.map (fun ω => (L ω,Y ω))) :
    s.snd.map F = μ.map Y := by
  have he := congrArg Measure.snd hj
  rw [Measure.snd_map_prodMk hl hy,Measure.snd,
    Measure.map_map measurable_snd (G.prodCongr F).measurable] at he
  rw [Measure.snd,Measure.map_map F.measurable measurable_snd]
  exact he

theorem pilot_information [StandardBorelSpace D] [Nonempty D] (P : Measure U)
    [IsProbabilityMeasure P] (hl : Measurable L) (hy : Measurable Y)
    (hj : s.map (G.prodCongr F) = μ.map (fun ω => (L ω,Y ω))) :
    klDiv s (P.prod s.snd) = klDiv (μ.map L) (P.map G) + mi μ L Y := by
  have hf := right_law μ s G F hl hy hj
  have he := kl_rearrange s (P.prod s.snd) (G.prodCongr F)
  have hp := Measure.map_prod_map P s.snd G.measurable F.measurable
  rw [hf] at hp
  rw [hj] at he
  erw [← hp] at he
  let : IsProbabilityMeasure (μ.map (fun z => (L z,Y z))) :=
    (Measure.isProbabilityMeasure_map_iff (hl.prodMk hy).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P.map G) :=
    (Measure.isProbabilityMeasure_map_iff G.measurable.aemeasurable).mpr inferInstance
  rw [he,ListIndex.chain,ListIndex.info,Measure.fst_map_prodMk hl hy]
  rfl

end Six.OutputSecond

namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal


section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {l u m r s : ℕ} {L : Ω → Space l} {B : Ω → Space u} {Z : Ω → Space m}
    (G : Space s ≃ᵐ Space l) (F : Space r ≃ᵐ Space u × Space m)
    (J : Measure (Space s × Space r)) [IsProbabilityMeasure J] (x : Word r)
    {g q : ℝ} {K : ℝ≥0∞}

theorem split_reading
    (hg : 0 < g) (hl : Measurable L) (hb : Measurable B) (hz : Measurable Z) (hs : r = u + m)
    (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hf : (normal r g).map F = (normal u g).prod (normal m g))
    (hG : (normal s q).map G = normal l q)
    (hj : J.map (G.prodCongr F) = μ.map (fun ω => (L ω,B ω,Z ω))) (hk : K ≠ ∞)
    (hK : K = klDiv J ((normal s q).prod J.snd)) (hX : J.snd = x.law g) :
    MemLp B 2 μ ∧ MemLp Z 2 μ ∧
    klDiv (μ.map (fun ω => (B ω,Z ω))) ((normal u g).prod (normal m g)) ≠ ∞ ∧
    mi μ L (fun ω => (B ω,Z ω)) ≠ ∞ ∧
    x.H g - 2 * K.toReal =
      pairH μ B Z g g - 2 * (mi μ L (fun ω => (B ω,Z ω))).toReal -
        2 * (klDiv (μ.map L) (normal l q)).toReal := by
  have hh := right_law μ J G F hl (hb.prodMk hz) hj
  rw [hX] at hh
  have hu := split_output μ x F hg hb hz hs hn hf hh
  have he := hK.trans (pilot_information μ J G F (normal s q) hl (hb.prodMk hz) hj)
  rw [hG] at he
  have hf₀ := ENNReal.add_ne_top.mp (he.symm.trans_ne hk)
  refine ⟨hu.1,hu.2.1,hu.2.2.1,hf₀.2,?_⟩
  rw [hu.2.2.2, he, ENNReal.toReal_add hf₀.1 hf₀.2]
  ring

end

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x y : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (a : ℝ) {g p θ : ℝ}

local notation "r" => Fintype.card (Aᶜ : Finset κ)
local notation "s" => Fintype.card A

instance pilot_probability (θ : ℝ) : IsProbabilityMeasure (pilot x y e A a θ) := by
  have h : Measurable (fun z : (Space n × x.I) × Space s =>
      (FrameLabel.project e A (x.X z.1.2) + z.2, measured x e A a z.1)) :=
    (((measurable_of_finite (FrameLabel.project e A ∘ x.X)).comp measurable_fst.snd).add
      measurable_snd).prodMk ((measured_measurable x e A a).comp measurable_fst)
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

theorem pilotKL_eq (p θ : ℝ) :
    pilotKL x y e A a p θ =
      klDiv (pilot x y e A a θ) ((normal s (p+θ)).prod (pilot x y e A a θ).snd) := by
  have h : (pilot x y e A a θ).snd = ((y.law 1).prod x.p.dist).map (measured x e A a) :=
    HeatShift.observation_snd _ ((measurable_of_finite
      (FrameLabel.project e A ∘ x.X)).comp measurable_snd) (measured_measurable x e A a) _
  rw [h,pilotKL]

end Six.OutputSecond
