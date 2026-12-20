import Six.SyncJoinScale

/-! Initial smoothing for the actual joint entropy. The noise on the
side block is kept throughout. The original displacement may depend
on the Gaussian noise of the first observation. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real HeatShift
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n m : ℕ} {F D Z : Ω → Space n} {Y : Ω → Space m}
  {S P : Fin n → ℝ} {T : Fin m → ℝ}

def side (Y : Ω → Space m) (z : Ω × Space m) := Y z.1 + z.2

theorem side_meas (hy : Measurable Y) : Measurable (side Y) :=
  (hy.comp measurable_fst).add measurable_snd

theorem fresh (hf : Measurable F) (hy : Measurable Y)
    (G : Measure (Space n)) (R : Measure (Space m))
    [IsProbabilityMeasure G] [IsProbabilityMeasure R] :
    observation (μ.prod R) (F ∘ Prod.fst) (side Y) G = readings μ F Y G R := by
  have hp := ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := R) (ν := G))).comp
    (measurePreserving_prodAssoc μ R G)
  rw [HeatShift.observation, readings, ← hp.map_eq, Measure.map_map (read_meas hf hy) hp.measurable]
  rfl

theorem independent (R : Measure (Space m)) [IsProbabilityMeasure R]
    (hf : Measurable F) (hy : Measurable Y) (hz : Measurable Z)
    (G : Measure (Space n)) [IsProbabilityMeasure G]
    (h : μ.map (fun ω => ((F ω,Y ω), Z ω)) = (μ.map (fun ω => (F ω,Y ω))).prod G) :
    (μ.prod R).map (fun p => ((F p.1, side Y p),Z p.1)) =
      ((μ.prod R).map (fun p => (F p.1,side Y p))).prod G := by
  let L : Space m × (Space n × Space m) → Space n × Space m :=
    fun z => (z.2.1,z.2.2+z.1)
  have hl : Measurable L := measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst)
  have he := SyncDecouple.source_independent R (hf.prodMk hy) hz hl G h
  have hs : (μ.prod R).map Prod.swap = R.prod μ := Measure.prod_swap
  rw [← hs, Measure.map_map (by unfold L; fun_prop) measurable_swap,
    Measure.map_map (by unfold L; fun_prop) measurable_swap] at he
  exact he

def initialKL (μ : Measure Ω) (F D Z : Ω → Space n) (Y : Ω → Space m)
    (P S : Fin n → ℝ) (T : Fin m → ℝ) :=
  let ν := μ.prod (gaussian (axes m) T)
  klDiv (ν.map (fun z => (F z.1 + D z.1 + Z z.1, side Y z)))
    ((gaussian (axes n) (fun i => P i + S i)).prod (ν.map (side Y)))

def initialPsi (μ : Measure Ω) (F D Z : Ω → Space n) (Y : Ω → Space m)
    (P S : Fin n → ℝ) (T : Fin m → ℝ) :=
  H μ (units T Y) + (∑ i, log (T i)) - 2 * (initialKL μ F D Z Y P S T).toReal

def heatedPsi (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m)
    (P S : Fin n → ℝ) (T : Fin m → ℝ) :=
  H μ (join (units S X) (units T Y)) + (∑ i, log (T i)) -
    ∑ i, reference (P i) (S i) (moment μ X i)

/-- The decoupling inequality with the right hand side written in the
coordinates used by the synchronized path. -/
theorem decouple (hf : Measurable F) (hd : Measurable D) (hz : Measurable Z)
    (hy : Measurable Y) (hi : MemLp F 2 μ) (hj : MemLp D 2 μ) (hl : MemLp Y 2 μ)
    {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) (hS : ∀ i, 0 < S i)
    (hub : ∀ i, S i ≤ K) (hp : ∀ i, 0 ≤ P i) (ht : ∀ i, 0 < T i)
    (h : μ.map (fun ω => ((F ω,Y ω),Z ω)) =
      (μ.map (fun ω => (F ω,Y ω))).prod (gaussian (axes n) S))
    (hfin : initialKL μ F D Z Y P S T ≠ ∞) :
    initialPsi μ F D Z Y P S T ≤
      heatedPsi μ (F+D) Y P (fun i => S i + 2*s) T + K*(∫ ω, ‖D ω‖^2 ∂μ)/s^2 := by
  let R := gaussian (axes m) T
  let U := fun i => S i + 2*s
  let G := gaussian (axes n) U
  have hU (i) : 0 < U i := add_pos (hS i) (by positivity)
  have hD := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hj
  have ha := SyncDecouple.diagonal (μ := μ.prod R)
    (F := F ∘ Prod.fst) (D := D ∘ Prod.fst) (Z := Z ∘ Prod.fst)
    (axes n) S P (hf.comp measurable_fst) (hd.comp measurable_fst) (side_meas hy)
    (hz.comp measurable_fst) hs (hD.comp_fst R) hK hS hub hp
    (independent R hf hy hz _ h) (H μ (units T Y)) hfin
  have hb := (physical (P := P) (hf.add hd) hy (hi.add hj) hl hU ht
    (fun i => add_pos_of_nonneg_of_pos (hp i) (hU i))).2
  have ho : observation (μ.prod R) ((F ∘ Prod.fst) + (D ∘ Prod.fst)) (side Y) G =
      readings μ (F+D) Y G R := fresh (hf.add hd) hy G R
  have hr : (readings μ (F+D) Y G R).snd = (μ.prod R).map (side Y) := by
    rw [← ho]
    exact observation_snd _ ((hf.add hd).comp measurable_fst) (side_meas hy) _
  change H μ (units T Y) - 2*(initialKL μ F D Z Y P S T).toReal ≤
    H μ (units T Y) - 2*(klDiv
      (observation (μ.prod R) ((F ∘ Prod.fst)+(D ∘ Prod.fst)) (side Y) G)
      ((gaussian (axes n) (fun i => P i + U i)).prod ((μ.prod R).map (side Y)))).toReal +
      K*(∫ z, ‖D z.1‖^2 ∂μ.prod R)/s^2 at ha
  rw [ho, ← hr, integral_fun_fst (fun ω => ‖D ω‖^2), probReal_univ, one_smul] at ha
  change H μ (units T Y) - 2*(klDiv (readings μ (F+D) Y G R)
    ((gaussian (axes n) (fun i => P i + U i)).prod (readings μ (F+D) Y G R).snd)).toReal =
    H μ (join (units U (F+D)) (units T Y)) - ∑ i, reference (P i) (U i) (moment μ (F+D) i) at hb
  rw [hb] at ha
  unfold initialPsi heatedPsi
  rw [add_sub_right_comm, add_sub_right_comm (H μ (join _ _))]
  exact (add_le_add_left ha _).trans_eq (add_right_comm _ _ _)

end Six.SyncJoin
