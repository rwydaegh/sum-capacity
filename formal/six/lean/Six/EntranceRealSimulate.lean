import Six.EntranceRealRelease
import Six.EntranceRealMerge
import Six.EntranceRealPaddedNoise

/-! A direct simulation of the observation on the increased-heat
interval. The interfering word is read at heat s/g on its entire
space. Its private coordinates are discarded before adding the
independent direct word and the private Gaussian noise. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows HighExtras Finset Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

private theorem group_noise {W J E V : Type} [MeasurableSpace W] [MeasurableSpace J]
    [MeasurableSpace E] [MeasurableSpace V]
    (μ : Measure W) (ν : Measure J) (α : Measure E) (β : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    MeasurePreserving (fun z : (W × E) × (J × V) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod α).prod (ν.prod β)) ((μ.prod ν).prod (α.prod β)) := by
  have hh := Pilots.merge (Kernel.const W α) (Kernel.const J β)
    (Kernel.const (W × J) (α.prod β)) (MeasurePreserving.id (μ.prod ν)) (fun _ _ => rfl)
  rw [Measure.compProd_const,Measure.compProd_const,Measure.compProd_const] at hh
  exact hh

namespace Classes

variable {ι Ω W J V : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace J] [MeasurableSpace V]
    {n l m : ℕ} (a : Classes ι (Fin n) (Space n) Ω)
    (μ : Measure W) (ν : Measure J) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Finset (Fin n)) (h : Fin m ≃ ↥S)
    (L : Space l →ₗ[ℝ] Space m) (f : OrthonormalBasis (Fin l) ℝ (Space l))
    (X : W → Space l) (Y : J → Space n)
    (b g s t : ℝ)

local notation "γ" => stdGaussian (Space n)
local notation "γ'" => stdGaussian (Space l)

def weakRead (z : W × Space l) := X z.1 + rootMap f (fun _ => s/g) z.2

def addDirect (z : Space l × (J × Space n)) :=
  Y z.2.1 + (Padding.signal a.e S h L b z.1 + Padding.rest a.e S (√t • z.2.2))

set_option maxHeartbeats 550000 in
theorem simulated {N : W × J → Ω} {I : W × J → ι} (ha : a.Tagged (μ.prod ν) N I)
    (e : Ω ≃ᵐ V) (T : Fin n → ℝ)
    (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (hR : MeasurePreserving (ResidualProject.read a.e S h) (stdGaussian _) (stdGaussian _))
    (hb : b^2 = g) (hg : 0 < g) (hs : 0 < s) (hT : ∀ i, T i = if i ∈ S then s else t)
    (he : ∀ w j, a.X (N (w,j)) (I (w,j)) = Y j + Padding.signal a.e S h L b (X w)) :
    a.Represents T ((μ.prod γ').prod (ν.prod γ))
      (fun z => e (N (z.1.1,z.2.1)))
      (fun z => a.addDirect S h L Y b t (weakRead f X g s z.1,z.2)) := by
  let c := b * √(s/g) / √s
  have hn := Padding.noise_law a.e S h L hL hR c (Padding.scale_sq hb hg hs)
  have ho := ((a.sample_law T).comp ((MeasurePreserving.prod
    (show MeasurePreserving (fun w => (N w,I w)) (μ.prod ν) (a.μ ⊗ₘ a.posterior) from ha)
      hn).comp (group_noise μ ν γ' γ)))
  refine ⟨e,?_⟩
  rw [← ho.map_eq,Measure.map_map (e.measurable.prodMap measurable_id) ho.measurable]
  congr 1
  funext z
  refine Prod.ext rfl ?_
  change a.X (N (z.1.1,z.2.1)) (I (z.1.1,z.2.1)) +
    rootMap a.e T (Padding.noise a.e S h L c (z.1.2,z.2.2)) =
    Y z.2.1 + (Padding.signal a.e S h L b (X z.1.1 + rootMap f (fun _ => s/g) z.1.2) +
      Padding.rest a.e S (√t • z.2.2))
  rw [he,add_assoc]
  exact congrArg (Y z.2.1 + ·) (Padding.combine a.e S h L f (a := b) (g := g)
    T hT hs (X z.1.1) (z.1.2,z.2.2)).symm

end Classes
end Six.EntranceReal

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows HighExtras Finset Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {ι Ω W : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace W] {n l m : ℕ}
    (a : Classes ι (Fin n) (Space n) Ω)
    (μ : Measure W) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem Tagged.center_measurable {N : W → Ω} {I : W → ι} (h : a.Tagged μ N I) :
    Measurable (fun z => a.X (N z) (I z)) := by
  have hh : Measurable (fun z => (N z,I z)) :=
    (show MeasurePreserving (fun w => (N w,I w)) μ _ from h).measurable
  have hm : Measurable (fun w => ∑ j, (a.q w).prob j • a.x j) :=
    Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp a.hq).smul measurable_const
  exact ((measurable_of_finite a.x).comp hh.snd).sub (hm.comp hh.fst)

theorem Tagged.relabel {N : W → Ω} {I : W → ι} (h : a.Tagged μ N I)
    {A : Type} [MeasurableSpace A] (e : Ω ≃ᵐ A) (s : ℝ) :
    a.Represents (fun _ => s) (μ.prod (stdGaussian (Space n))) (fun z => e (N z.1))
      (fun z => a.X (N z.1) (I z.1) + rootMap a.e (fun _ => s) z.2) := by
  have hp := (a.sample_law (fun _ => s)).comp (Tagged.draw a μ h)
  refine ⟨e,?_⟩
  rw [← hp.map_eq,Measure.map_map (e.measurable.prodMap measurable_id) hp.measurable]
  rfl

variable {A J V U C ι' Ω' : Type} [Fintype ι'] [MeasurableSpace ι'] [MeasurableSingletonClass ι']
    [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace J] [MeasurableSpace V]
    [MeasurableSpace U] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (ν : Measure J) [IsProbabilityMeasure ν]
    (d : Classes ι' (Fin l) (Space l) Ω') (r : Refinement a A)
    (S : Finset (Fin n)) (h : Fin m ≃ ↥S)
    (L : Space l →ₗ[ℝ] Space m)
    (Y : J → Space n)
    (b g s t : ℝ)

local notation "γ" => stdGaussian (Space n)
local notation "γ'" => stdGaussian (Space l)

set_option maxHeartbeats 650000 in
def see {N : W × J → A} {I : W × J → ι}
    {P : W → Ω'} {R : W → ι'}
    {D : W → V} {H : W → C} {K : J → U}
    (ho : a.Tagged (μ.prod ν) (r.R ∘ N) I)
    (hn : r.full.Tagged (μ.prod ν) N I)
    (hw : d.Tagged μ P R)
    (e : Ω ≃ᵐ V × U) (e' : A ≃ᵐ (V × U) × C) (f : Ω' ≃ᵐ V × C)
    (hD : Measurable D) (hH : Measurable H) (hK : Measurable K) (hY : Measurable Y)
    (he : ∀ w j, e (r.R (N (w,j))) = (D w,K j))
    (he' : ∀ w j, e' (N (w,j)) = ((D w,K j),H w))
    (hf : ∀ w, f (P w) = (D w,H w))
    (T : Fin n → ℝ)
    (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (hR : MeasurePreserving (ResidualProject.read a.e S h) (stdGaussian _) (stdGaussian _))
    (hb : b^2 = g) (hg : 0 < g) (hs : 0 < s) (hT : ∀ i, T i = if i ∈ S then s else t)
    (hc : ∀ w j, a.X (r.R (N (w,j))) (I (w,j)) =
      Y j + Padding.signal a.e S h L b (d.X (P w) (R w))) :
    r.Visible T d (s/g) := by
  let X (z : W) := d.X (P z) (R z)
  have hx : Measurable X := Tagged.center_measurable d μ hw
  have hO : Measurable (weakRead d.e X g s) :=
    (hx.comp measurable_fst).add ((rootMap d.e (fun _ => s/g)).continuous.measurable.comp measurable_snd)
  have hF : Measurable (a.addDirect S h L Y b t) := by
    unfold addDirect Padding.signal
    fun_prop
  refine ⟨W × Space l,J × Space n,V,U,C,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,μ.prod γ',ν.prod γ,
    inferInstance,inferInstance,D ∘ Prod.fst,H ∘ Prod.fst,weakRead d.e X g s,K ∘ Prod.fst,
    a.addDirect S h L Y b t,hD.comp measurable_fst,hH.comp measurable_fst,hO,
    hK.comp measurable_fst,hF,?_,?_,?_⟩
  · have hh := Tagged.relabel d μ hw f (s/g)
    simp_rw [hf] at hh
    exact hh
  · have hh := a.simulated μ ν S h L d.e X Y b g s t ho e T hL hR hb hg hs hT hc
    simp only [Function.comp_apply,he] at hh
    exact hh
  · have hh := r.full.simulated μ ν S h L d.e X Y b g s t hn e' T hL hR hb hg hs hT hc
    simp_rw [he'] at hh
    exact hh

end Six.EntranceReal.Classes
