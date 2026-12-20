import Six.WeakFrame
import Six.NoisyLaw

/-! # The law obtained from the received word by adding noise

The complementary observation is projected and scaled before adding
independent noise. The first output keeps its original scale.
-/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation WeakNoise
open scoped Classical

variable {ι : Type} [MeasurableSpace ι] {l m n p : ℕ} (μ : Measure ι)
    (X : ι → Space l) (Y : ι → Space p) (L : Measure (Space l)) (N : Measure (Space p))

def pair :=
  (μ.prod (L.prod N)).map (fun z => (X z.1 + z.2.1, Y z.1 + z.2.2))

theorem pair_meas (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun z : ι × Space l × Space p => (X z.1 + z.2.1, Y z.1 + z.2.2)) :=
  ((hx.comp measurable_fst).add measurable_snd.fst).prodMk
    ((hy.comp measurable_fst).add measurable_snd.snd)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure N]
    (T Q : Measure (Space m)) [IsProbabilityMeasure T]
    {F : Space p → Space m} {g r : ℝ}

theorem read_pair (hx : Measurable X) (hy : Measurable Y) (hf : Measurable F)
    (ha : ∀ z y, F (z+y) = F z + F y) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hp : MeasurePreserving (fun z => F z.1 + z.2) (N.prod T) Q) :
    read (pair μ X Y (normal l g) N) T (fun z => F z.1 + z.2) r =
      pair μ X (F ∘ Y) (normal l (g+r)) Q := by
  let R := normal l r
  let G := normal l g
  have hs := ((HotAugment.normal_add l hg hr).prod hp).comp
    ((regroup_law G N R T).comp ((MeasurePreserving.id (G.prod N)).prod
      (Measure.measurePreserving_swap (μ := T) (ν := R))))
  have hu := ((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ
    (G.prod N) (T.prod R))
  have hm := pair_meas X Y hx hy
  have he := Measure.map_prod_map (μ.prod (G.prod N)) (T.prod R) hm measurable_id
  rw [Measure.map_id] at he
  rw [WeakNoise.read,pair,pair]
  unfold G R at he
  rw [he,Measure.map_map (read_meas _ hp.measurable)
    (hm.prodMap measurable_id),← hu.map_eq,
    Measure.map_map (pair_meas X (F ∘ Y) hx (hf.comp hy)) hu.measurable]
  congr 1
  funext z
  exact Prod.ext (add_assoc _ _ _) ((congrArg (· + z.2.1) (ha _ _)).trans (add_assoc _ _ _))

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    (x y : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (S : Finset κ)
    (g a : ℝ)

theorem output_pair :
    output x y e S g a = pair (x.p.dist.prod y.p.dist)
      (fun z => FrameLabel.project e S (x.X z.1 + a • y.X z.2))
      (fun z => FrameLabel.project e Sᶜ (x.X z.1 + a • y.X z.2))
      (normal (Fintype.card S) g) (normal (Fintype.card (Sᶜ : Finset κ)) g) := by
  let U := normal (Fintype.card (Sᶜ : Finset κ)) g
  let V := normal (Fintype.card S) g
  have hp := ((Noisy.join_index x y a).prod
    (Measure.measurePreserving_swap (μ := V) (ν := U)))
  have hm : Measurable (fun z : (x.join y a).I × Space (Fintype.card (Sᶜ : Finset κ)) ×
      Space (Fintype.card S) => LowAxes.split e S ((x.join y a).X z.1) + z.2) :=
    ((measurable_of_finite (LowAxes.split e S ∘ (x.join y a).X)).comp measurable_fst).add
      measurable_snd
  unfold U V at hp
  rw [WeakNoise.output, LowConditional.joint_eq,
    LowAxes.block_normal _ _ (q := g) (fun _ _ => rfl),
    LowAxes.block_normal _ _ (q := g) (fun _ _ => rfl),
    Measure.map_map measurable_swap hm]
  erw [← hp.map_eq,
    Measure.map_map (measurable_swap.comp hm) hp.measurable]
  rfl

end Six.CrossWeak
