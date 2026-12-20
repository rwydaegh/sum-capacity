import Six.FineBlockNoise

/-! The two Gaussian pilot contributions in the direct coordinates.
The second word can have either sign. The noise seen on any axis
depends on the squared gain. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real HeatBlocks
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))
    (s : ι → Bool) (z : ι → Bool × Bool) (a θ : ℝ)

def mask (s : ι → Bool) : Space n →L[ℝ] Space n :=
  FineRotation.diag e (fun i => if s i then 0 else 1)

def masked (i : ι) := if s i then 0 else θ

theorem mask_law :
    MeasurePreserving (mask e s) (normal n θ) (gaussian e (masked s θ)) := by
  refine ⟨(mask e s).continuous.measurable,?_⟩
  rw [normal,gaussian,Measure.map_map (mask e s).continuous.measurable
    (show Measurable (fun x : Space n => √θ • x) by fun_prop)]
  apply congrArg (Measure.map · _)
  funext u
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply,Function.comp_apply,mask,rootMap,
    FineRotation.diag_inner,real_inner_smul_right,masked]
  cases s i <;> simp

theorem gain_mask_law (ht : 0 ≤ θ) :
    MeasurePreserving (fun u => a • mask e s u)
      (normal n θ) (gaussian e (masked s (a^2*θ))) := by
  have he := (mask_law e s (a^2*θ)).comp (GaussianInputs.scale a ht)
  simpa only [Function.comp_def,map_smul] using he

def pilotHeat (i : ι) :=
  masked (Prod.snd ∘ z) θ i + masked (Prod.fst ∘ z) (a^2*θ) i

omit [Fintype ι] in
theorem masked_nonneg (ht : 0 ≤ θ) (i : ι) : 0 ≤ masked s θ i := by
  unfold masked
  split
  · exact le_rfl
  · exact ht

omit [Fintype ι] in
theorem pilotHeat_nonneg (ht : 0 ≤ θ) (i : ι) : 0 ≤ pilotHeat z a θ i :=
  add_nonneg (masked_nonneg _ _ ht _) (masked_nonneg _ _ (mul_nonneg (sq_nonneg a) ht) _)

theorem pilotNoise_law (ht : 0 ≤ θ) :
    MeasurePreserving (fun u : Space n × Space n =>
      mask e (Prod.snd ∘ z) u.1 + a • mask e (Prod.fst ∘ z) u.2)
      ((normal n θ).prod (normal n θ)) (gaussian e (pilotHeat z a θ)) :=
  (FineBlock.gaussian_add e _ _ (masked_nonneg _ _ ht)
    (masked_nonneg _ _ (mul_nonneg (sq_nonneg a) ht))).comp
    ((mask_law e (Prod.snd ∘ z) θ).prod (gain_mask_law e (Prod.fst ∘ z) a θ ht))

end Six.EntranceReal.Stop
