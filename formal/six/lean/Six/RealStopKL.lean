import Six.SyncJoinDecouple

/-! Express the initial comparison functional as entropy relative
to the kept-block reference times Lebesgue measure. The active marginal
is a Gaussian mixture with arbitrary square-integrable centers. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real HeatBlocks
open scoped ENNReal

variable {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} {Y : Ω → Space r}
    {ρ : Measure A} [IsProbabilityMeasure ρ]
    {J : Measure (A × Space r)} [IsProbabilityMeasure J] {g : A × Space r → ℝ}

theorem unit_psi (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (hg : Measurable g) (hp : ∀ z, 0 < g z)
    (hJ : J = (ρ.prod volume).withDensity (fun z => ENNReal.ofReal (g z)))
    (hs : J.snd = SyncJoin.law μ Y)
    (hj : Integrable (fun z => -log (g z)) J) :
    klDiv J (ρ.prod J.snd) ≠ ∞ ∧
    SyncJoin.H μ Y - 2 * (klDiv J (ρ.prod J.snd)).toReal =
      2 * (∫ z, -log (g z) ∂J) - r * (1 + log (2 * π)) := by
  have hd := Smoothed.measurable_density (μ := μ) hy
  have hd' := Smoothed.density_pos (μ := μ) hy
  have hm : J.snd = volume.withDensity (fun y => ENNReal.ofReal (Smoothed.density μ Y y)) :=
    hs.trans (Smoothed.observation_law hy)
  have hc : Integrable (fun y => -log (Smoothed.density μ Y y)) (J.map Prod.snd) := by
    change Integrable _ J.snd
    rw [hm, integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hd' _).le] using
      Smoothed.integrable_entropy hy hi.norm.integrable_sq
  have hR : ρ.prod J.snd = (ρ.prod volume).withDensity
      (fun z : A × Space r => ENNReal.ofReal (Smoothed.density μ Y z.2)) := by
    rw [hm, prod_withDensity_right hd.ennreal_ofReal]
  obtain ⟨hf,he⟩ := Smoothed.kl_of_densities hg (hd.comp measurable_snd)
    hp (fun _ => hd' _) hJ hR hj (hc.comp_measurable measurable_snd)
  have hh : (∫ z, -log (Smoothed.density μ Y z.2) ∂J) = Smoothed.entropy μ Y := by
    rw [← integral_map (f := fun z => -log (Smoothed.density μ Y z))
      measurable_snd.aemeasurable hd.log.neg.aestronglyMeasurable]
    change (∫ z, -log (Smoothed.density μ Y z) ∂J.snd) = _
    rw [hm, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hd' _).le, Smoothed.entropy]
  refine ⟨hf,?_⟩
  simp only [Function.comp_apply] at he
  rw [he,hh,SyncJoin.H]
  ring

variable {t : ℝ} (ht : 0 < t)

def lift (A : Type) [MeasurableSpace A] (r : ℕ) (ht : 0 < t) :
    A × Space r ≃ᵐ A × Space r :=
  (MeasurableEquiv.refl A).prodCongr
    (SyncJoin.roots (S := fun _ => t) (fun _ : Fin r => ht))

include ht in
theorem lift_apply (z : A × Space r) :
    lift A r ht z = (z.1, √t • z.2) := by
  change (z.1, rootMap (SyncJoin.axes r) (fun _ => t) z.2) = _
  rw [rootMap, FineRotation.diag_const]

include ht in
theorem side_map (hy : Measurable Y) :
    (SyncJoin.law μ (SyncJoin.units (fun _ => t) Y)).map
      (SyncJoin.roots (S := fun _ => t) (fun _ : Fin r => ht)) =
      (μ.prod (normal r t)).map (SyncJoin.side Y) := by
  let R := SyncJoin.roots (S := fun _ => t) (fun _ : Fin r => ht)
  have hR : MeasurePreserving R (stdGaussian (Space r)) (normal r t) := by
    refine ⟨R.measurable, ?_⟩
    change HeatBlocks.gaussian (SyncJoin.axes r) (fun _ => t) = _
    exact FineBlock.gaussian_const _ _
  have hx := (MeasurePreserving.id μ).prod hR
  have hm : Measurable (fun z : Ω × Space r => SyncJoin.units (fun _ => t) Y z.1 + z.2) :=
    ((SyncJoin.units_meas (fun _ => t) hy).comp measurable_fst).add measurable_snd
  rw [SyncJoin.law, Measure.map_map R.measurable hm,
    ← hx.map_eq, Measure.map_map (SyncJoin.side_meas hy) hx.measurable]
  congr 1
  funext z
  change rootMap (SyncJoin.axes r) (fun _ => t)
    (inverseRoot (SyncJoin.axes r) (fun _ => t) (Y z.1) + z.2) = Y z.1 + R z.2
  rw [map_add, rootMap_inv _ _ (fun _ => ht)]
  rfl

include ht in
theorem physical_psi (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (hg : Measurable g) (hp : ∀ z, 0 < g z)
    (hJ : J = (ρ.prod volume).withDensity (fun z => ENNReal.ofReal (g z)))
    (hs : (J.map (lift A r ht)).snd = (μ.prod (normal r t)).map (SyncJoin.side Y))
    (hj : Integrable (fun z => -log (g z)) J) :
    let V := (μ.prod (normal r t)).map (SyncJoin.side Y)
    let D := klDiv (J.map (lift A r ht)) (ρ.prod V)
    D ≠ ∞ ∧ SyncJoin.H μ (SyncJoin.units (fun _ => t) Y) - 2 * D.toReal =
      2 * (∫ z, -log (g z) ∂J) - r * (1 + log (2 * π)) := by
  let R := SyncJoin.roots (S := fun _ => t) (fun _ : Fin r => ht)
  have hs' : J.snd.map R = (μ.prod (normal r t)).map (SyncJoin.side Y) := by
    rw [← hs, Measure.snd, Measure.snd, Measure.map_map R.measurable measurable_snd,
      Measure.map_map measurable_snd (lift A r ht).measurable]
    rfl
  have he : J.snd = SyncJoin.law μ (SyncJoin.units (fun _ => t) Y) := by
    apply R.map_measurableEquiv_injective
    exact hs'.trans (side_map ht hy).symm
  have hu := unit_psi (SyncJoin.units_meas (fun _ => t) hy)
    (SyncJoin.units_lp (fun _ => t) hi) hg hp hJ he hj
  have hr : (ρ.prod J.snd).map (lift A r ht) =
      ρ.prod ((μ.prod (normal r t)).map (SyncJoin.side Y)) := by
    change (ρ.prod J.snd).map (Prod.map id R) = _
    rw [← Measure.map_prod_map _ _ measurable_id R.measurable, Measure.map_id, hs']
  rw [kl_rearrange _ _ (lift A r ht),hr] at hu
  exact hu

end Six.EntranceReal.Stop
