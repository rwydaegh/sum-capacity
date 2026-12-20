import Six.AngleGeometry
import Six.Comparison
import Six.FramePower
import Six.Frames

/-! A coordinate block of the terminal observation controls the rotation
loss. The rest of the terminal word can depend arbitrarily on that block. -/
noncomputable section
namespace Six.AngleBridge

open MeasureTheory ProbabilityTheory InformationTheory Real Letters AngleGeometry
open scoped ENNReal RealInnerProductSpace

universe u
variable {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Coordinates occupied by the normalized pilot within the larger word. -/
def select (j : ι ↪ κ) (x : V κ) : V ι := WithLp.toLp 2 (fun i => x (j i))

lemma select_normal (j : ι ↪ κ) :
    MeasurePreserving (select j) (stdGaussian (V κ)) (stdGaussian (V ι)) := by
  have h (I : Type u) [Fintype I] :
      MeasurePreserving (@WithLp.toLp 2 (I → ℝ))
        (Measure.pi (fun _ : I => gaussianReal 0 1)) (stdGaussian (V I)) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hm := (h κ).symm (MeasurableEquiv.toLp 2 _)
  have hh : MeasurePreserving (fun x : κ → ℝ => fun i : ι => x (j i))
      (Measure.pi (fun _ : κ => gaussianReal 0 1))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (j i)), ?_⟩
    have hu := iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => aemeasurable_id)
    have hi := hu.precomp j.injective
    have he := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)
    exact he.trans (congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) (j i)).map_eq))
  exact (h ι).comp (hh.comp hm)

lemma select_reference (j : ι ↪ κ) :
    (GaussianList.gaussian (V κ) 3).map (select j) = GaussianList.gaussian (V ι) 3 := by
  have hm := (select_normal j).measurable
  rw [GaussianList.gaussian_eq_map _ (by norm_num), GaussianList.gaussian_eq_map _ (by norm_num),
    Measure.map_map hm (by fun_prop), ← (select_normal j).map_eq,
    Measure.map_map (by fun_prop) hm]
  rfl

def pilot (μ : Measure (V ι)) (P θ : ℝ) :=
  (heat μ 1 θ).map (fun x => (√(P+θ))⁻¹ • x)

lemma select_heat (j : ι ↪ κ) {ν : Measure (V κ)} {μ : Measure (V ι)} {P θ : ℝ}
    (hj : ν.map (select j) = pilot μ P θ) :
    (heat ν 1 2).map (select j) = observation μ P θ := by
  have hm := (select_normal j).measurable
  have he : (heat ν 1 2).map (select j) = heat (ν.map (select j)) 1 2 := by
    unfold heat
    rw [Measure.map_map hm (by fun_prop), ← (select_normal j).map_eq,
      Measure.map_prod_map _ _ hm hm, Measure.map_map (by fun_prop) (hm.prodMap hm)]
    rfl
  rw [he, hj, observation, pilot]
  have hc : Measurable (fun x : V ι => (√(P+θ))⁻¹ • x) := by fun_prop
  have hprod := Measure.map_prod_map (heat μ 1 θ) (stdGaussian (V ι)) hc measurable_id
  rw [Measure.map_id] at hprod
  unfold heat
  unfold heat at hprod
  rw [hprod, Measure.map_map (by fun_prop) (hc.prodMap measurable_id)]
  congr 1
  funext x
  simp

/-- Twice the KL divergence of the full terminal word after heat two. -/
def terminal (ν : Measure (V κ)) :=
  2 * (klDiv (heat ν 1 2) (GaussianList.gaussian (V κ) 3)).toReal

theorem data_processing (j : ι ↪ κ) {ν : Measure (V κ)} [IsProbabilityMeasure ν]
    {μ : Measure (V ι)} {P θ : ℝ} (hν : Integrable (fun x => ‖x‖^2) ν)
    (hj : ν.map (select j) = pilot μ P θ) :
    loss μ P θ ≤ terminal ν := by
  let : IsProbabilityMeasure (GaussianList.gaussian (V κ) 3) :=
    GaussianList.gaussian_probability (by norm_num)
  apply loss_le_of_map (select_normal j).measurable (select_heat j hj) (select_reference j)
  rw [kl_heat _ _ (by norm_num) (by norm_num)]
  exact (kl_unit hν _ (by norm_num)).1

open Letters.Channel

variable {n : ℕ} (x y : Word n)

/-- Take all the sender's high coordinates in its own frame, including
the axes on which the other sender uses low power in both frames. -/
def axes (a : ι → Space n) (m : x.I) : V ι :=
  WithLp.toLp 2 (fun k => ⟪a k, x.X m⟫)

def blockLaw (a : ι → Space n) : Measure (V ι) := x.p.dist.map (axes x a)

instance law_probability (a : ι → Space n) : IsProbabilityMeasure (blockLaw x a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite (axes x a)).aemeasurable).mpr
    inferInstance

lemma integrable_block (a : ι → Space n) :
    Integrable (fun z => ‖z‖^2) (blockLaw x a) := by
  rw [blockLaw, integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable]
  exact Integrable.of_finite

lemma block_power (a : ι → Space n) (k : ι) :
    coordinate (blockLaw x a) k = ⟪a k, x.cov (a k)⟫ := by
  rw [coordinate, blockLaw, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    Entropy.Law.integral_dist, x.cov_sq]
  rfl

variable {v : Comparison.Reference} {f : Comparison.Frame} {i : Comparison.Row} {δ θ R : ℝ}

lemma scale (hv : Comparison.Valid v δ) (ht : θ ≤ 1) :
    2+v.g*θ ≤ v.g*PhasePrice.P0 v.g v.s := by
  rw [PhasePrice.P0, mul_div_cancel₀ _ hv.hg.ne']
  linarith only [mul_le_mul_of_nonneg_left ht hv.hg.le, hv.hg',
    hv.hδ, (abs_lt.mp hv.near.s_close).1, exp_one_gt_d9]

/-- At each paired axis the power comparison follows from the original
spectral cutoff. The joint terminal word is needed only for its actual
high-block marginal and the full divergence. -/
theorem geometry (S : Finset ι) (a b : ι → Space n) (s c : ι → ℝ)
    (j : ι ↪ κ) {ν : Measure (V κ)} [IsProbabilityMeasure ν]
    (hv : Comparison.Valid v δ) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hc : Capped v.g R x y)
    (hangle : ∀ k ∈ S, Planes.Angle (FrameCov.low x v.g) (FrameCov.low y v.g)
      (a k) (b k) (s k) (c k))
    (hν : Integrable (fun z => ‖z‖^2) ν)
    (hj : ν.map (select j) = pilot (blockLaw x a) (PhasePrice.P0 v.g v.s) θ)
    (hG : i.G = terminal ν) (hB : f.B = weight S s)
    (hΔ : i.mom.Δ = change S s (fun k => ⟪b k, x.cov (b k)⟫) (blockLaw x a)) :
    Comparison.Geometry v f i := by
  have hs (k) (hk : k ∈ S) : (s k)^2 ≤ 1 := by
    linarith only [(hangle k hk).circle, sq_nonneg (c k)]
  have ha (k) (hk : k ∈ S) : 1/2 ≤ v.g * coordinate (blockLaw x a) k := by
    rw [block_power]
    exact (FrameCov.axis_bounds x y hv.hg.le hc (hangle k hk)).1
  have hb (k) (hk : k ∈ S) : v.g * ⟪b k, x.cov (b k)⟫ ≤ 1/2 := by
    exact (FrameCov.axis_bounds x y hv.hg.le hc (hangle k hk)).2
  obtain ⟨hpos, hcost⟩ := geometry_angle S s (fun k => ⟪b k,x.cov (b k)⟫)
    (integrable_block x a) hv.hg ht (scale hv ht') hs ha hb
  rw [← hΔ] at hpos hcost
  rw [← hB] at hcost
  exact ⟨hpos, _, hcost, (data_processing j hν hj).trans_eq hG.symm⟩

/-- The measured loss can be read directly as the difference of the
high powers before and after the frame rotation. -/
theorem geometry_of_power (S : Finset ι) (a b : ι → Space n) (s c : ι → ℝ)
    (j : ι ↪ κ) {ν : Measure (V κ)} [IsProbabilityMeasure ν]
    (hv : Comparison.Valid v δ) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hc : Capped v.g R x y)
    (hangle : ∀ k ∈ S, Planes.Angle (FrameCov.low x v.g) (FrameCov.low y v.g)
      (a k) (b k) (s k) (c k))
    (hν : Integrable (fun z => ‖z‖^2) ν)
    (hj : ν.map (select j) = pilot (blockLaw x a) (PhasePrice.P0 v.g v.s) θ)
    (hG : i.G = terminal ν) (hB : f.B = weight S s)
    (hΔ : i.mom.Δ = (∑ k ∈ S, FrameCov.axisPower x (a k)) -
      ∑ k ∈ S, FrameCov.axisPower x (c k • a k - s k • b k)) :
    Comparison.Geometry v f i := by
  apply geometry x y S a b s c j hv ht ht' hc hangle hν hj hG hB
  rw [hΔ, (FrameCov.geometry_power x y hv.hg hc S hangle).1]
  simp only [AngleGeometry.change, block_power, FrameCov.axisPower]

/-- Jointly realizing the message and an independent pilot noise identifies
the pilot marginal. Other coordinates may also use that noise. -/
theorem pilot_eq_of_joint (a : ι → Space n) (j : ι ↪ κ) {P : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {m : Ω → x.I} {N : Ω → V ι} {W : Ω → V κ}
    (hW : Measurable W) (hm : Measurable m) (hN : Measurable N)
    (hj : ρ.map (fun ω => (m ω,N ω)) = x.p.dist.prod (stdGaussian (V ι)))
    (hw : ∀ᵐ ω ∂ρ, select j (W ω) =
      (√(P+θ))⁻¹ • (axes x a (m ω) + √θ • N ω)) :
    (ρ.map W).map (select j) = pilot (blockLaw x a) P θ := by
  have ha := measurable_of_finite (axes x a)
  have hprod := Measure.map_prod_map x.p.dist (stdGaussian (V ι)) ha measurable_id
  rw [Measure.map_id, ← hj] at hprod
  have hu : Measurable (fun z : V ι × V ι => (1:ℝ) • z.1 + √θ • z.2) := by fun_prop
  rw [Measure.map_map (select_normal j).measurable hW, pilot, heat, blockLaw, hprod,
    Measure.map_map (ha.prodMap measurable_id) (hm.prodMk hN),
    Measure.map_map hu ((ha.prodMap measurable_id).comp (hm.prodMk hN)),
    Measure.map_map (by fun_prop) (hu.comp ((ha.prodMap measurable_id).comp (hm.prodMk hN)))]
  apply Measure.map_congr
  filter_upwards [hw] with ω hω
  simpa using hω

section Frames

open Planes Finset
variable {P Q : Space n →ₗ[ℝ] Space n} (d : Decomposition P Q) (w : ℝ) (r : Bool)

/-- Direct high axis expressed in the sender's own coordinates. -/
def direct (b : Block P Q) (j : Bool) :=
  Frames.c b • Frames.hi b j - Frames.s b • Frames.lo b j

/-- Only paired planes contribute to the high power lost by rotation. -/
theorem power_eq :
    (∑ k : Frames.active d w r, FrameCov.axisPower x (Frames.hi k.val.val r)) -
      (∑ k : Frames.active d w r, FrameCov.axisPower x (direct k.val.val r)) =
    (∑ k ∈ Frames.pairs d w r, FrameCov.axisPower x (Frames.hi k.val.val r)) -
      ∑ k ∈ Frames.pairs d w r, FrameCov.axisPower x (direct k.val.val r) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  symm
  refine sum_subset (subset_univ _) ?_
  intro k _ h
  have ha := (mem_filter.mp k.property).2
  have hn : ¬ Frames.paired w k.val.val = true := by
    intro hp
    exact h (mem_filter.mpr ⟨mem_univ _, hp⟩)
  generalize k.val.val = b at ha hn ⊢
  cases b with
  | line => simp [direct, Frames.c, Frames.s]
  | plane => simp [Frames.lineType, hn] at ha

/-- The comparison row for either sender in a joint spectral decomposition. -/
theorem geometry_of_frame {I : Type} [Fintype I] (j : Frames.active d w r ↪ I)
    {ν : Measure (V I)} [IsProbabilityMeasure ν]
    (hv : Comparison.Valid v δ) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hc : Capped v.g R x y)
    (hp : (if r then Q else P) = FrameCov.low x v.g)
    (hq : (if r then P else Q) = FrameCov.low y v.g)
    (hν : Integrable (fun z => ‖z‖^2) ν)
    (hj : ν.map (select j) = pilot (blockLaw x (fun k : Frames.active d w r =>
      Frames.hi k.val.val r)) (PhasePrice.P0 v.g v.s) θ)
    (hG : i.G = terminal ν) (hB : f.B = Frames.B d w)
    (hΔ : i.mom.Δ = (∑ k : Frames.active d w r, FrameCov.axisPower x (Frames.hi k.val.val r)) -
      ∑ k : Frames.active d w r, FrameCov.axisPower x (direct k.val.val r)) :
    Comparison.Geometry v f i := by
  apply geometry_of_power x y (Frames.pairs d w r) (fun k => Frames.hi k.val.val r)
    (fun k => Frames.lo k.val.val r) (fun k => Frames.s k.val.val) (fun k => Frames.c k.val.val)
    j hv ht ht' hc _ hν hj hG (hB.trans (Frames.B_eq d w r)) (hΔ.trans (power_eq x d w r))
  intro k hk
  rw [← hp, ← hq]
  exact Frames.paired_angle d w r k hk

end Frames

end Six.AngleBridge
