import Six.SyncJoinPsi

/-! Restore the physical variances of both observations. Scaling both
the measured law and its reference preserves conditional divergence. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n m : ℕ} {X : Ω → Space n} {Y : Ω → Space m}
  {S P : Fin n → ℝ} {T : Fin m → ℝ}

def roots (hs : ∀ i, 0 < S i) : Space n ≃ᵐ Space n :=
  ⟨⟨rootMap (axes n) S, inverseRoot (axes n) S,
    inv_rootMap (axes n) S hs, rootMap_inv (axes n) S hs⟩,
    (rootMap _ _).continuous.measurable, (inverseRoot _ _).continuous.measurable⟩

def units (S : Fin n → ℝ) (X : Ω → Space n) := inverseRoot (axes n) S ∘ X

theorem units_meas (S : Fin n → ℝ) (hx : Measurable X) : Measurable (units S X) :=
  (inverseRoot _ _).continuous.measurable.comp hx

omit [IsProbabilityMeasure μ] in
theorem units_lp (S : Fin n → ℝ) (hi : MemLp X 2 μ) : MemLp (units S X) 2 μ :=
  hi.continuousLinearMap_comp _

omit [MeasurableSpace Ω] in
theorem units_apply (S : Fin n → ℝ) (X : Ω → Space n) (ω : Ω) (i : Fin n) :
    units S X ω i = (√(S i))⁻¹ * X ω i := by
  simpa only [units, Function.comp_apply, inverseRoot, axes, EuclideanSpace.basisFun_inner] using
    FineRotation.diag_inner (axes n) (fun j => (√(S j))⁻¹) i (X ω)

omit [IsProbabilityMeasure μ] in
theorem moment_units (X : Ω → Space n) (i : Fin n) (hs : 0 < S i) :
    moment μ (units S X) i = moment μ X i / S i := by
  simp only [moment, units_apply, mul_pow, inv_pow, sq_sqrt hs.le, integral_const_mul, div_eq_inv_mul]

theorem root_ref (hs : ∀ i, 0 < S i) (hp : ∀ i, 0 < P i) :
    (gaussian (axes n) (fun i => P i/S i)).map (roots hs) = gaussian (axes n) P := by
  rw [gaussian, gaussian, Measure.map_map (roots hs).measurable (rootMap _ _).continuous.measurable]
  congr 1
  funext z
  change rootMap (axes n) S (rootMap (axes n) _ z) = _
  ext i
  rw [root_apply, root_apply, root_apply, sqrt_div (hp i).le,
    ← mul_assoc, mul_div_cancel₀ _ (sqrt_pos.mpr (hs i)).ne']

theorem readings_scale (hx : Measurable X) (hy : Measurable Y)
    (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i) :
    (pair μ (units S X) (units T Y)).map ((roots hs).prodCongr (roots ht)) =
    readings μ X Y (gaussian (axes n) S) (gaussian (axes m) T) := by
  have ha : MeasurePreserving (roots hs) (stdGaussian (Space n)) (gaussian (axes n) S) :=
    ⟨(roots hs).measurable,rfl⟩
  have hb : MeasurePreserving (roots ht) (stdGaussian (Space m)) (gaussian (axes m) T) :=
    ⟨(roots ht).measurable,rfl⟩
  have h := (MeasurePreserving.id μ).prod (ha.prod hb)
  rw [pair, readings, readings,
    Measure.map_map ((roots hs).prodCongr (roots ht)).measurable
      (read_meas (units_meas S hx) (units_meas T hy)),
    ← h.map_eq, Measure.map_map (read_meas hx hy) h.measurable]
  congr 1
  funext z
  change (rootMap (axes n) S (inverseRoot (axes n) S (X z.1) + z.2.1),
    rootMap (axes m) T (inverseRoot (axes m) T (Y z.1) + z.2.2)) =
    (X z.1 + rootMap (axes n) S z.2.1, Y z.1 + rootMap (axes m) T z.2.2)
  rw [map_add, map_add, rootMap_inv _ _ hs, rootMap_inv _ _ ht]

def reference (p s u : ℝ) := log (p+s) - log s + (u-p)/(p+s)

theorem reference_eq {p s : ℝ} (u : ℝ) (hs : 0 < s) (hp : 0 < p+s) :
    price ((p+s)/s) (u/s) = reference p s u := by
  rw [price, reference, log_div hp.ne' hs.ne']
  field_simp
  ring

theorem physical (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i) (hp : ∀ i, 0 < P i + S i) :
    let J := readings μ X Y (gaussian (axes n) S) (gaussian (axes m) T)
    let D := klDiv J ((gaussian (axes n) (fun i => P i + S i)).prod J.snd)
    D ≠ ∞ ∧ H μ (units T Y) - 2*D.toReal =
      H μ (join (units S X) (units T Y)) - ∑ i, reference (P i) (S i) (moment μ X i) := by
  intro J D
  let U := pair μ (units S X) (units T Y)
  let A := gaussian (axes n) (fun i => (P i + S i)/S i)
  have hU : IsProbabilityMeasure U := readings_prob (units_meas S hx) (units_meas T hy) _ _
  have hA : IsProbabilityMeasure A := by unfold A; infer_instance
  have he : U.map ((roots hs).prodCongr (roots ht)) = J := readings_scale hx hy hs ht
  have hm : U.snd.map (roots ht) = J.snd := by
    rw [← he, Measure.snd, Measure.snd, Measure.map_map measurable_snd
      ((roots hs).prodCongr (roots ht)).measurable, Measure.map_map (roots ht).measurable measurable_snd]
    rfl
  have hc : klDiv U (A.prod U.snd) = D := by
    rw [kl_rearrange _ _ ((roots hs).prodCongr (roots ht)), he]
    change klDiv J ((A.prod U.snd).map (Prod.map (roots hs) (roots ht))) = _
    rw [← Measure.map_prod_map _ _ (roots hs).measurable (roots ht).measurable, hm,
      show A.map (roots hs) = gaussian (axes n) (fun i => P i + S i) from root_ref hs hp]
  have h := psi (units_meas S hx) (units_meas T hy) (units_lp S hi) (units_lp T hj)
    (fun i => div_pos (hp i) (hs i))
  dsimp only at h
  have hu : U.snd = law μ (units T Y) := pair_snd (units_meas S hx) (units_meas T hy)
  rw [hu] at hc
  change klDiv (pair μ (units S X) (units T Y))
    ((gaussian (axes n) (fun i => (P i+S i)/S i)).prod (law μ (units T Y))) = D at hc
  rw [hc] at h
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment_units X i (hs i), reference_eq _ (hs i) (hp i)]

end Six.SyncJoin
