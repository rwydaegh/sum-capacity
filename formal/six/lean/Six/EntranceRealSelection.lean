import Six.EntranceRealClassCost

/-! The two original posterior classes enjoy the no-gain property
almost surely. Zero-weight classes have no effect on the actual
experiment, even if an arbitrary distribution was chosen there. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge Finset Label Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

private theorem positive_weight {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Law ι) : ∀ᵐ i ∂p.dist, 0 < p.prob i := by
  let S := {i | ¬ 0 < p.prob i}
  have hm : MeasurableSet S := Set.Finite.measurableSet (Set.toFinite _)
  rw [ae_iff]
  change p.dist S = 0
  rw [Law.dist,Measure.sum_apply _ hm,tsum_fintype]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · have hh : p.prob i = 0 := le_antisymm (not_lt.mp hi) (p.nonneg _)
    simp [hh]
  · simp [Measure.dirac_apply' _ hm,hi]

variable {n : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob))
    (S : Finset (Fin F.dimV)) (V : Fin G.count → Space F.dimV) (a : ℝ)
    {r ρ g : ℝ}

local notation "B" => coarse x y k F G s t hs ht S (Pair.signal F.symbol V a) hp hq
local notation "Ω₀" => joint x y k F G s t hs ht

theorem positive :
    ∀ᵐ z ∂Ω₀, 0 < (s z.1.1).weight.prob z.2.1 ∧ 0 < (t z.1.2).weight.prob z.2.2 := by
  have hm : Measurable (fun z : Side x y F G => (weights x y k F G s t z.1).prob z.2) := by
    refine measurable_from_prod_countable_left fun i => ?_
    exact ((measurable_pi_apply i.1).comp (hs.comp measurable_fst)).mul
      ((measurable_pi_apply i.2).comp (ht.comp measurable_snd))
  have hz : ∀ᵐ z ∂Ω₀, 0 < (weights x y k F G s t z.1).prob z.2 :=
    Measure.ae_compProd_of_ae_ae (measurableSet_lt measurable_const hm)
      (ae_of_all _ fun z => positive_weight (weights x y k F G s t z))
  filter_upwards [hz] with z h
  have hx := (s z.1.1).weight.nonneg z.2.1
  have hy := (t z.1.2).weight.nonneg z.2.2
  change 0 < (s z.1.1).weight.prob z.2.1 * (t z.1.2).weight.prob z.2.2 at h
  exact ⟨lt_of_le_of_ne hx (fun he => by rw [← he,zero_mul] at h; exact lt_irrefl _ h),
    lt_of_le_of_ne hy (fun he => by rw [← he,mul_zero] at h; exact lt_irrefl _ h)⟩

theorem correlation (ha : a^2 = g) (hr : 0 < r) (hd : 0 < ρ)
    (ho : ∀ w, (s w).Optimal (units (√r) F.symbol) (1+ρ))
    (ho' : ∀ w, (t w).Optimal (units (√r) G.symbol) (1+ρ))
    (hv : ∀ p : Law (Fin G.count), NoGain (units (√r) G.symbol) (1+ρ) p →
      Heat.Correlation p (units (√r) (center p V)) ρ) :
    ∀ᵐ w ∂(B).μ, Heat.Correlation ((B).q w) (units (√((1+g)*r)) ((B).X w)) ρ := by
  filter_upwards [positive x y k F G s t hs ht] with z hz
  let p := (s z.1.1).post z.2.1
  let q := (t z.1.2).post z.2.2
  have hx : NoGain (units (√r) F.symbol) (1+ρ) p := Split.Optimal.noGain (ho z.1.1) hz.1
  have hy : NoGain (units (√r) G.symbol) (1+ρ) q := Split.Optimal.noGain (ho' z.1.2) hz.2
  have he : units (√r) (center p F.symbol) =
      fun i => units (√r) F.symbol i - (√r)⁻¹ • (∑ j, p.prob j • F.symbol j) := by
    funext i
    exact smul_sub _ _ _
  refine Pair.joined_correlation p q F.symbol V a ha hr hd.le ?_ (hv q hy)
  rw [he]
  exact NoGain.delta (NoGain.translate hx ((√r)⁻¹ • (∑ j, p.prob j • F.symbol j))) hd

end Six.EntranceReal.Pilots
