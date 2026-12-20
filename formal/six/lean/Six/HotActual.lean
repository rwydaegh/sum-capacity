import Six.HotDraw
import Six.HotPilot
import Six.HotAxes
import Six.HotAugment

/-!
# The actual side observation at heat D + 4

Start with the early pilot and its posterior. The part reading has
one unit of noise. Give the first two side readings a further unit
after the Gaussian comparison. The common low reading stays at D.
-/

noncomputable section
namespace Six.HotDraw

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real PilotCharge
  Comparison HotAugment
open scoped ENNReal ProbabilityTheory

variable {n m l : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (F : Space d.dimK ≃ᵐ Space m × Space l)

def pilot (z : Tag x d) := F (√k.θ • z.1)

theorem pilot_meas : Measurable (pilot x k d F) :=
  F.measurable.comp (measurable_fst.const_smul (√k.θ))

def base (z : Tag x d) : Triple m d.dimV l :=
  (((pilot x k d F z).1,tagMean x k d s z),(pilot x k d F z).2)

include h in
theorem base_meas : Measurable (base x k d s F) :=
  (((pilot_meas x k d F).fst).prodMk (tagMean_meas x k d s h)).prodMk
    (pilot_meas x k d F).snd

def signal (z : x.I) : Triple m d.dimV l :=
  (((F (d.pilot (x.X z))).1,d.part (x.X z)),(F (d.pilot (x.X z))).2)

def triple (z : Tag x d × Fin d.count) : Triple m d.dimV l :=
  (((pilot x k d F z.1).1,d.symbol z.2),(pilot x k d F z.1).2)

theorem triple_meas : Measurable (triple x k d F) :=
  ((((pilot_meas x k d F).comp measurable_fst).fst).prodMk
    ((measurable_of_finite d.symbol).comp measurable_snd)).prodMk
    ((pilot_meas x k d F).comp measurable_fst).snd

theorem restore_put :
    (hotLaw x k d s h).map (put (base x k d s F)) =
      HotAugment.add ((hotJoint x k d s h).map (triple x k d F)) 0 1 0 := by
  let g (z : Space d.dimV × Tag x d) :=
    (((pilot x k d F z.2).1,z.1),(pilot x k d F z.2).2)
  have hg : Measurable g :=
    (((pilot_meas x k d F).comp measurable_snd).fst.prodMk measurable_fst).prodMk
      ((pilot_meas x k d F).comp measurable_snd).snd
  have he := congrArg (fun μ => Measure.map g μ) (hot_restore x k d s h)
  have hm : Measurable (fun z : Tag x d × Space d.dimV =>
      (tagMean x k d s z.1 + z.2,z.1)) :=
    (((tagMean_meas x k d s h).comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have hn : Measurable (fun z : (Tag x d × Fin d.count) × Space d.dimV =>
      (d.symbol z.1.2 + z.2,z.1.1)) :=
    (((measurable_of_finite d.symbol).comp measurable_fst.snd).add measurable_snd).prodMk
      measurable_fst.fst
  dsimp only [FineBlock.restore,FineInformation.added,Function.comp_def] at he
  rw [Measure.map_map hg hm,Measure.map_map hg hn] at he
  rw [add_middle,NoisyDisclosure.append_map _ _ (triple_meas x k d F)
    (f := fun z => ((z.1.1.1,z.1.1.2 + z.2),z.1.2)) (by fun_prop)]
  exact he

theorem pilot_put (hF : MeasurePreserving F (normal d.dimK k.θ)
    ((normal m k.θ).prod (normal l k.θ))) (hAdd : ∀ z w, F (z+w) = F z + F w)
    (hθ : 0 < k.θ) :
    (hotJoint x k d s h).map (triple x k d F) =
      HotAugment.add (x.p.dist.map (signal x d F)) k.θ 0 k.θ := by
  rw [add_pilot,NoisyDisclosure.append_map x.p.dist ((normal m k.θ).prod (normal l k.θ)) (measurable_of_finite (signal x d F))
    (f := fun z => ((z.1.1.1 + z.2.1,z.1.1.2),z.1.2 + z.2.2)) (by fun_prop)]
  exact hot_split x k d s h F hF hAdd hθ

variable (D : ℝ)

/-- Draw the same increments before comparing the two residuals.
The pilot already carries variance θ in both outer blocks. -/
def noises := HotAugment.ν (m := m) (n := d.dimV) (l := l)
  (D+3-k.θ) (D+2) (D-k.θ)

instance noises_prob : IsProbabilityMeasure (noises (m := m) (l := l) x k d D) := by
  unfold noises
  infer_instance

abbrev kernel := draw (noises x k d D) (base_meas x k d s h F)

def reference := HeatBlocks.gaussian d.basis (fun j => d.Q j + 1)

instance reference_prob : IsProbabilityMeasure (reference x d) := by
  unfold reference
  infer_instance

def replacement :=
  HotShift.raw ((hotTags x k d s h).prod (reference x d)) (kernel x k d s h F D)

instance replacement_prob : IsProbabilityMeasure (replacement x k d s h F D) := by
  unfold replacement
  infer_instance

theorem actual (hF : MeasurePreserving F (normal d.dimK k.θ)
    ((normal m k.θ).prod (normal l k.θ))) (hAdd : ∀ z w, F (z+w) = F z + F w)
    (hθ : 0 < k.θ) (hD : 1 ≤ D) :
    HotShift.fresh (HotShift.raw (hotLaw x k d s h) (kernel x k d s h F D)) =
      HotAugment.add (x.p.dist.map (signal x d F)) (D+4) (D+4) D := by
  have ha : 0 ≤ D+3-k.θ := by linarith only [hD,k.θ_le]
  have hb : 0 ≤ D+2 := by linarith only [hD]
  have hc : 0 ≤ D-k.θ := sub_nonneg.mpr (k.θ_le.trans hD)
  have he := raw_eq (noises x k d D) (base_meas x k d s h F) (hotLaw x k d s h)
  change _ = HotAugment.add ((hotLaw x k d s h).map (put (base x k d s F)))
    (D+3-k.θ) (D+2) (D-k.θ) at he
  rw [restore_put, pilot_put x k d s h F hF hAdd hθ] at he
  unfold kernel
  rw [he, HotShift.fresh, ← add_fresh]
  rw [add_add _ hθ.le le_rfl hθ.le le_rfl zero_le_one le_rfl,
    add_add _ (add_nonneg hθ.le le_rfl) (add_nonneg le_rfl zero_le_one) (add_nonneg hθ.le le_rfl)
      ha hb hc]
  rw [add_add _ (add_nonneg (add_nonneg hθ.le le_rfl) ha)
    (add_nonneg (add_nonneg le_rfl zero_le_one) hb)
    (add_nonneg (add_nonneg hθ.le le_rfl) hc) zero_le_one zero_le_one le_rfl]
  congr 1 <;> ring

theorem cost (hF : MeasurePreserving F (normal d.dimK k.θ)
    ((normal m k.θ).prod (normal l k.θ))) (hAdd : ∀ z w, F (z+w) = F z + F w)
    (hθ : 0 < k.θ) (hD : 1 ≤ D) :
    (HotAugment.add (x.p.dist.map (signal x d F)) (D+4) (D+4) D).snd =
      (replacement x k d s h F D).snd ∧
    CostLow.info (HotAugment.add (x.p.dist.map (signal x d F)) (D+4) (D+4) D) ≤
      CostLow.info (replacement x k d s h F D) + ENNReal.ofReal
        ((1+v.g*v.r) * (∫ y, deviation x k d s 1 y ∂law x k d)/2) := by
  obtain ⟨K,hK,hpair,hi,hcost⟩ := hot_partner x k d s h
  have he := HotShift.comparison (hotLaw x k d s h) K (reference x d)
    (kernel x k d s h F D) hpair hi
  rw [hot_fst, actual x k d s h F D hF hAdd hθ hD] at he
  exact ⟨he.1, he.2.trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hcost zero_le_two)))⟩

end Six.HotDraw
