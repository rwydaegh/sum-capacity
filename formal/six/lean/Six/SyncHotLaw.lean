import Six.SyncJoinProfile
import Six.HotAugment
import Six.LowConditional

/-! Block Gaussian laws for the continuation. Only the high block
carries the Gaussian in the comparison coupling. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real SyncJoin GaussianInputs FrameLabel

variable {n m : ℕ}

def highProfile (n m : ℕ) (u : ℝ) :=
  cat (fun _ : Fin n => (0:ℝ)) (fun _ : Fin m => u^2)

theorem highProfile_nonneg (u : ℝ) (i : Fin (n+m)) : 0 ≤ highProfile n m u i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [highProfile,cat_left]
  · rw [highProfile,cat_right]
    exact sq_nonneg _

theorem highProfile_zero (S : Finset (Fin (n+m))) (u : ℝ)
    (hs : ∀ i : Fin m, Fin.natAdd n i ∉ S) : ∀ i ∈ S, highProfile n m u i = 0 := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro _
    rw [highProfile,cat_left]
  · exact fun h => (hs j h).elim

theorem high_normal (n m : ℕ) (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    MeasurePreserving (fun z => stack (0 : Space n) (u • z)) (normal m v)
      (gaussian (axes (n+m)) (fun i => v * highProfile n m u i)) := by
  have he : (fun i => v * highProfile n m u i) =
      cat (fun _ : Fin n => (0:ℝ)) (fun _ : Fin m => u^2*v) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [highProfile,cat_left,mul_zero]
    · simp only [highProfile,cat_right,mul_comm]
  rw [he,← pack_gaussian,FineBlock.gaussian_const,FineBlock.gaussian_const,
    HotAugment.normal_zero,Measure.dirac_prod]
  have ha := GaussianInputs.scale (n := m) u hv
  have hb : MeasurePreserving (Prod.mk (0 : Space n)) (normal m (u^2*v))
      ((normal m (u^2*v)).map (Prod.mk (0 : Space n))) := ⟨measurable_prodMk_left,rfl⟩
  have hc := (pack n m).measurable
  exact (show MeasurePreserving (pack n m) _ _ from ⟨hc,rfl⟩).comp (hb.comp ha)

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {P Q : Measure (Space n)}
    {X : Ω → Space n} {Y : Ξ → Space n}

theorem plus_law [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : MeasurePreserving X μ P) (hy : MeasurePreserving Y ν Q) :
    MeasurePreserving (fun z => X z.1 + Y z.2) (μ.prod ν) (P ∗ Q) := by
  have hp : MeasurePreserving (fun z : Space n × Space n => z.1+z.2)
      (P.prod Q) (P ∗ Q) := ⟨measurable_fst.add measurable_snd,rfl⟩
  exact hp.comp (hx.prod hy)

theorem merge (R : Measure (Space n)) [IsProbabilityMeasure R]
    {A B C : Fin n → ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ i, A i+B i = C i) :
    (R ∗ gaussian (axes n) A) ∗ gaussian (axes n) B = R ∗ gaussian (axes n) C := by
  rw [Measure.conv_assoc,show gaussian (axes n) A ∗ gaussian (axes n) B =
    gaussian (axes n) (fun i => A i+B i) from (FineBlock.gaussian_add _ _ _ ha hb).map_eq,
    funext he]

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Law ι) (V : ι → Space n) (T : Fin n → ℝ)

theorem law_conv :
    HeatBlocks.law (axes n) p V T = (p.dist.map V) ∗ gaussian (axes n) T :=
  (plus_law (show MeasurePreserving V p.dist (p.dist.map V) from ⟨measurable_of_finite _,rfl⟩)
    (show MeasurePreserving (rootMap (axes n) T) (stdGaussian (Space n))
      (gaussian (axes n) T) from ⟨(rootMap _ _).continuous.measurable,rfl⟩)).map_eq

theorem hot_swap (S : Finset (Fin n)) (b t : ℝ) :
    hot p.dist (project (axes n) S ∘ V) (project (axes n) Sᶜ ∘ V) b t =
      2 * (CostLow.divergence (LowConditional.joint (axes n) p V S (fun _ => t)) (b+t)).toReal := by
  let A := project (axes n) S ∘ V
  let B := project (axes n) Sᶜ ∘ V
  let G := normal (Fintype.card S) t
  let H := normal (Fintype.card (↥(Sᶜ : Finset (Fin n)))) t
  let J := readings p.dist A B G H
  have ha := measurable_of_finite A
  have hb := measurable_of_finite B
  have hJ : IsProbabilityMeasure J := readings_prob ha hb _ _
  have he : J.map Prod.swap = LowConditional.joint (axes n) p V S (fun _ => t) := by
    have hu := (MeasurePreserving.id p.dist).prod (Measure.measurePreserving_swap (μ := G) (ν := H))
    rw [LowConditional.two_heats _ _ _ _ _ (u := t) (t := t) (fun _ _ => rfl) (fun _ _ => rfl)]
    change (readings p.dist A B G H).map Prod.swap = readings p.dist B A H G
    rw [readings,readings,Measure.map_map measurable_swap (read_meas ha hb),← hu.map_eq,
      Measure.map_map (read_meas hb ha) hu.measurable]
    rfl
  change 2 * (klDiv J ((normal _ (b+t)).prod J.snd)).toReal = _
  rw [← he,CostLow.divergence,Measure.fst_map_swap,← HeatShift.swap J
    ((normal _ (b+t)).prod J.snd),Measure.prod_swap]

end Six.SyncHot
