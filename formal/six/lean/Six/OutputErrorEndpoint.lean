import Six.OutputErrorWhiten
import Six.OutputErrorWhite
import Six.OutputErrorData
import Six.OutputErrorSamples

/-! # Physical endpoint entropies of the rotated path

The same diagonal Gaussian component is present at both amplitudes.
An orthogonal change of the two independent noises realizes each
whitened observation and its side information jointly. Consequently
the reference constants cancel in the difference.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory
  Real OutputSecond Smoothed HeatBlocks FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω Ξ B ι : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] [MeasurableSpace Ξ]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} (e : OrthonormalBasis ι ℝ (Space n)) (c : ι → ℝ)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {Y O R : Ω → Space n} {L : Ω → B} {S : Ξ → B × Space n} {V : Ξ → Space n}
    {τ d : ℝ}

local notation "E" => Space n
local notation "γ" => stdGaussian E
local notation "A" => whitening c (postDev τ d)
local notation "H" => retained τ d Y L
local notation "M" => Measure.prod (ρ.prod γ) γ

def variances (c : ι → ℝ) (τ d : ℝ) (i : ι) := ((whitening c (postDev τ d) i)⁻¹)^2

def physical (e : OrthonormalBasis ι ℝ (Space n)) (c : ι → ℝ) (τ : ℝ)
    (Y O R : Ω → E) (l : ℝ) (z : (Ω × E) × E) :=
  diag e c (clean τ Y z) + O z.1.1 + l • R z.1.1

def side (τ d : ℝ) (Y : Ω → E) (L : Ω → B) (z : (Ω × E) × E) :=
  (L z.1.1,high τ d Y z)

def normalized (Y O R : Ω → E) (L : Ω → B) (τ d l : ℝ) :=
  2 * conditional ((ρ.prod γ).map (retained τ d Y L))
    (condDistrib id (retained τ d Y L) (ρ.prod γ)) (curve e c τ d Y O R l)

omit [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
theorem endpoint_law (hc : ∀ i, 0 < c i) (ht : 0 < τ) (hd : 0 < d)
    (hy : Measurable Y) (ho : Measurable O) (hr : Measurable R) (hl : Measurable L)
    (hs : Measurable S) (hv : Measurable V) (l : ℝ)
    (hm : Measurable H) (hx : Measurable (curve e c τ d Y O R l))
    (hlaw : μ.map (fun z => (V z,S z)) =
      (M).map (fun z => (physical e c τ Y O R l z,side τ d Y L z))) :
     μ.map (fun z => (diag e A (V z),S z)) =
      (M).map (fun z => (curve e c τ d Y O R l z.1 + z.2,H z.1)) := by
    let G := diag e A
    let F (z : E × B × E) := (G z.1,z.2)
    have hf : Measurable F := (G.measurable.comp measurable_fst).prodMk measurable_snd
    have hu : Measurable (fun z => (physical e c τ Y O R l z,side τ d Y L z)) := by
      unfold physical side high clean
      fun_prop
    have hj' : Measurable (fun z : (Ω × E) × E =>
        (curve e c τ d Y O R l z.1 + z.2,H z.1)) :=
      ((hx.comp measurable_fst).add measurable_snd).prodMk (hm.comp measurable_fst)
    have hp := orient_preserves e ρ ht hd
    change μ.map (F ∘ (fun z => (V z,S z))) = _
    rw [← Measure.map_map hf (hv.prodMk hs),hlaw,Measure.map_map hf hu]
    have hmap := Measure.map_map hj' hp.measurable (μ := M)
    rw [hp.map_eq] at hmap
    refine Eq.trans ?_ hmap.symm
    refine congrArg (Measure.map · M) (funext fun z => ?_)
    exact congrArg Prod.swap (written_eq e c Y O R L hc ht hd l z)

set_option maxHeartbeats 600000 in
theorem endpoint (hc : ∀ i, 0 < c i) (ht : 0 < τ) (hd : 0 < d)
    (hy : Measurable Y) (ho : Measurable O) (hr : Measurable R) (hl : Measurable L)
    (hY : MemLp Y 2 ρ) (hO : MemLp O 2 ρ) (hR : MemLp R 2 ρ)
    (hs : Measurable S) (hv : Measurable V) (hi : MemLp V 2 μ) (l : ℝ)
    (hlaw : μ.map (fun z => (V z,S z)) =
      (M).map (fun z => (physical e c τ Y O R l z,side τ d Y L z))) :
    conditionalKL μ V S 1 ≠ ∞ ∧
    conditionalH μ V S 1 = normalized e c ρ Y O R L τ d l -
      n * (1+log (2*π)) + ∑ i, log (variances c τ d i) := by
  let G := diag e A
  have ha (i) : 0 < A i :=
    mul_pos (inv_pos.mpr (hc i)) (inv_pos.mpr (postDev_pos ht hd))
  have hm : Measurable H := retained_meas Y L τ d hy hl
  have hx : Measurable (curve e c τ d Y O R l) :=
    (center_meas e c Y O τ d hy ho).add
      ((G.measurable.comp (hr.comp measurable_fst)).const_smul l)
  have hj : MemLp (curve e c τ d Y O R l) 2 (ρ.prod γ) :=
    (center_lp e c Y O ρ τ d hY hO).add
      (((hR.comp_fst γ).continuousLinearMap_comp G).const_smul l)
  have hh := endpoint_law e c ρ μ hc ht hd hy ho hr hl hs hv l hm hx hlaw
  have hw := white_entropy μ (ρ.prod γ) (S := S) («Y» := G ∘ V) (L := H)
    (X := curve e c τ d Y O R l) hs (G.measurable.comp hv) hm hx hj hh
  have he : inverseRoot e (variances c τ d) = G := by
    have hu : (fun i => (√(variances c τ d i))⁻¹) = A := by
      funext i
      rw [variances,sqrt_sq (inv_pos.mpr (ha i)).le,inv_inv]
    rw [inverseRoot,hu]
  have hp (i) : 0 < variances c τ d i := sq_pos_of_pos (inv_pos.mpr (ha i))
  have h₀ := undo_whitening e (variances c τ d) μ hp hs hv hi (by rw [he]; exact hw.1)
  have h₁ := entropyGiven_comp (μ := ρ.prod γ) hm measurable_id hx
  rw [Function.comp_id] at h₁
  rw [h₁] at hw
  rw [he,hw.2] at h₀
  exact ⟨h₀.1,h₀.2⟩


/- The order of the retained variables may differ in the two
calculations. Only the information available to the decoder matters. -/
omit [StandardBorelSpace B] [Nonempty B] in
theorem reorder {A₀ : Type} [MeasurableSpace A₀] {Z : Ξ → A₀}
    (j : A₀ ≃ᵐ B × Space n) (hz : Measurable Z) (hv : Measurable V) :
    conditionalKL μ V Z 1 = conditionalKL μ V (j ∘ Z) 1 ∧
    conditionalH μ V Z 1 = conditionalH μ V (j ∘ Z) 1 := by
  let f := (MeasurableEquiv.refl (Space n)).prodCongr j
  have := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have := (Measure.isProbabilityMeasure_map_iff (hv.prodMk hz).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have he := Measure.map_prod_map (GaussianInputs.normal n 1) (μ.map Z)
    measurable_id j.measurable
  rw [Measure.map_id,Measure.map_map j.measurable hz] at he
  have hh : conditionalKL μ V Z 1 = conditionalKL μ V (j ∘ Z) 1 := by
    rw [conditionalKL,Channel.kl_rearrange _ _ f,Measure.map_map f.measurable (hv.prodMk hz)]
    erw [← he]
    rfl
  exact ⟨hh,by rw [conditionalH,conditionalH,hh]⟩

set_option maxHeartbeats 600000 in
theorem contrast {A₀ : Type} [MeasurableSpace A₀] {Z : Ξ → A₀} {U : Ξ → Space n}
    (j : A₀ ≃ᵐ B × Space n)
    (hc : ∀ i, 0 < c i) (ht : 0 < τ) (hd : 0 < d)
    (hy : Measurable Y) (ho : Measurable O) (hr : Measurable R) (hl : Measurable L)
    (hY : MemLp Y 2 ρ) (hO : MemLp O 2 ρ) (hR : MemLp R 2 ρ)
    (hz : Measurable Z) (hu : Measurable U) (hv : Measurable V)
    (hi : MemLp U 2 μ) (hj : MemLp V 2 μ)
    (h₀ : μ.map (fun z => (U z,j (Z z))) =
      (M).map (fun z => (physical e c τ Y O R 0 z,side τ d Y L z)))
    (h₁ : μ.map (fun z => (V z,j (Z z))) =
      (M).map (fun z => (physical e c τ Y O R 1 z,side τ d Y L z))) :
    conditionalKL μ U Z 1 ≠ ∞ ∧ conditionalKL μ V Z 1 ≠ ∞ ∧
    conditionalH μ V Z 1 - conditionalH μ U Z 1 =
      normalized e c ρ Y O R L τ d 1 - normalized e c ρ Y O R L τ d 0 := by
  have ha := endpoint e c ρ μ hc ht hd hy ho hr hl hY hO hR
    (j.measurable.comp hz) hu hi 0 h₀
  have hb := endpoint e c ρ μ hc ht hd hy ho hr hl hY hO hR
    (j.measurable.comp hz) hv hj 1 h₁
  obtain ⟨he,hf⟩ := reorder μ j hz hu
  obtain ⟨hg,hh⟩ := reorder μ j hz hv
  refine ⟨he.trans_ne ha.1,hg.trans_ne hb.1,?_⟩
  rw [hh,hf,ha.2,hb.2]
  ring

end Six.OutputError.Reading
