import Letters.SharedLabels
import Letters.Heated
import Letters.ScoreTest

/-! At the center of the two-observation comparison, reflect the second
observation so that the noises have positive correlation. This changes its
signal to the negative signed cross gain times the original signal. Adding
fresh noise to the first observation gives the two unit-noise experiments. -/

noncomputable section

namespace Letters.SharedNoise

open MeasureTheory ProbabilityTheory InformationTheory Channel Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ}

abbrev Sample (u v : Sender n) :=
  ((u.W × u.I) × (v.W × v.I)) × (Space n × Space n)

def law (u v : Sender n) : Measure (Sample u v) :=
  (u.joint.dist.prod v.joint.dist).prod ((stdGaussian (Space n)).prod (stdGaussian (Space n)))

instance law_probability (u v : Sender n) : IsProbabilityMeasure (law u v) := by
  unfold law
  infer_instance

def correlated (ρ : ℝ) (z : Space n × Space n) :=
  ρ • z.1 + √(1 - ρ^2) • z.2

theorem measurable_correlated (ρ : ℝ) : Measurable (correlated (n := n) ρ) := by
  unfold correlated
  fun_prop

theorem correlated_law {ρ : ℝ} (h : ρ ^ 2 ≤ 1) :
    HasLaw (correlated (n := n) ρ) (stdGaussian (Space n))
      ((stdGaussian (Space n)).prod (stdGaussian (Space n))) := by
  have he : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by rw [sq_sqrt (sub_nonneg.mpr h)]; ring
  have hh := Heated.rotation (E := Space n) measurePreserving_fst.hasLaw
    measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id) he
  exact measurePreserving_fst.hasLaw.fun_comp hh

variable (u v : Sender n)

def first (w : Sample u v) := u.obs 1 w.1.1 w.2.1

def second (ρ : ℝ) (w : Sample u v) := v.obs 1 w.1.2 (correlated ρ w.2)

theorem measurable_first : Measurable (first u v) := by
  have hm : Measurable u.X := measurable_of_finite _
  unfold first Sender.obs
  fun_prop

theorem measurable_second (ρ : ℝ) : Measurable (second u v ρ) := by
  have hm : Measurable v.X := measurable_of_finite _
  unfold second Sender.obs correlated
  fun_prop

/-- Two unit-variance observations with correlation ρ, each retaining
its own label. The words are drawn before the two independent Gaussians. -/
def unitLaw (ρ : ℝ) : Measure ((u.W × Space n) × (v.W × Space n)) :=
  (law u v).map (fun w => (first u v w, second u v ρ w))

instance unitLaw_probability (ρ : ℝ) : IsProbabilityMeasure (unitLaw u v ρ) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_first u v).prodMk (measurable_second u v ρ)).aemeasurable).mpr inferInstance

/-- The first observation has variance √g. Its signal is √g times the
first input. Reflection of the second observation negates its signal. -/
def centerLaw (a g : ℝ) : Measure ((u.W × Space n) × (v.W × Space n)) :=
  (law u v).map (fun w =>
    ((u.mul (√g)).obs (√g) w.1.1 w.2.1,
     (v.mul (-a)).obs 1 w.1.2 (correlated (√(1 - √g)) w.2)))

theorem unitInfo_eq (ρ : ℝ) :
    ScoreTest.info (law u v) (first u v) (second u v ρ) =
      klDiv (unitLaw u v ρ) ((unitLaw u v ρ).fst.prod (unitLaw u v ρ).snd) := by
  rw [unitLaw, Measure.fst_map_prodMk (measurable_first u v) (measurable_second u v ρ),
    Measure.snd_map_prodMk (measurable_first u v) (measurable_second u v ρ)]
  rfl

section Gaussian

open GaussianBlock InformationDerivative TwoObservations

private abbrev noises (n : ℕ) :=
  (stdGaussian (Space n)).prod (stdGaussian (Space n))

private def join (z : Space n × Space n) : Pair.Space n :=
  WithLp.toLp 2 (Sum.elim (⇑z.1) (⇑z.2))

private theorem join_preserving :
    MeasurePreserving (join (n := n)) (noises n) (stdGaussian (Pair.Space n)) := by
  have h (I : Type) [Fintype I] : MeasurePreserving (@WithLp.toLp 2 (I → ℝ))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) (stdGaussian (EuclideanSpace ℝ I)) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hh (I : Type) [Fintype I] :
      MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
        (stdGaussian (EuclideanSpace ℝ I)) (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    (h I).symm (MeasurableEquiv.toLp 2 _)
  have he := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin n ⊕ Fin n => ℝ) (fun _ => gaussianReal 0 1)
  exact (h (Fin n ⊕ Fin n)).comp (he.comp ((hh (Fin n)).prod (hh (Fin n))))

private def blockNoise (r : ℝ) (z : Space n × Space n) : Pair.Space n :=
  join (d r • z.1 - c r • z.2, c r • z.1 + d r • z.2)

private theorem noise_preserving {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (blockNoise (n := n) r) (noises n) (stdGaussian (Pair.Space n)) := by
  let rot := fun z : Space n × Space n =>
    (c r • z.1 + d r • z.2, d r • z.1 - c r • z.2)
  have he : HasLaw rot (noises n) (noises n) :=
    Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) (rotation hr).1
  have hm : Measurable rot := by unfold rot; fun_prop
  exact join_preserving.comp (Measure.measurePreserving_swap.comp (he.measurePreserving hm))

private theorem coefficients {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    c r ^ 2 - d r ^ 2 = r ∧ 2 * c r * d r = √(1 - r ^ 2) := by
  constructor
  · rw [c, d, div_pow, div_pow, sq_sqrt (by linarith [hr.1]), sq_sqrt (by norm_num),
      sq_sqrt (sub_nonneg.mpr hr.2)]
    ring
  · rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, sqrt_mul (by linarith [hr.1])]
    unfold c d
    field_simp
    rw [sq_sqrt (by norm_num)]
    ring

private theorem first_noise {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : Space n × Space n) :
    project (d r) (c r) (blockNoise r z) = z.1 := by
  ext i
  simp [project, blockNoise, join]
  linear_combination z.1 i * (rotation hr).1

private theorem second_noise {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : Space n × Space n) :
    project (d r) (-c r) (blockNoise r z) = -correlated r z := by
  ext i
  simp [project, blockNoise, join, correlated]
  linear_combination -(z.1 i) * (coefficients hr).1 - (z.2 i) * (coefficients hr).2

end Gaussian

section Signals

open InformationDerivative GaussianBlock TwoObservations

private theorem conditions {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    0 < √(√g) ∧ √(1 - √g) ∈ Set.Icc (0 : ℝ) 1 ∧
    1 - √(1 - √g) ^ 2 = √g := by
  have hh : 0 < √g := sqrt_pos.mpr (by linarith)
  have he := sq_sqrt (show 0 ≤ g by linarith)
  have hr := sq_sqrt (show 0 ≤ 1 - √g by nlinarith)
  exact ⟨sqrt_pos.mpr hh, ⟨sqrt_nonneg _, by nlinarith⟩, by linarith⟩

private theorem project_words (X : u.I → Space n) (Y : v.I → Space n)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ij : u.I × v.I) :
    let M := blocks (fun i => ⇑(X i)) (fun j => ⇑(Y j)) (1 + r, 1 - r) ij
    project (d r) (c r) M = √(1 - r ^ 2) • X ij.1 ∧
    project (d r) (-c r) M = √(1 - r ^ 2) • Y ij.2 := by
  intro M
  rw [← (coefficients hr).2]
  constructor <;> ext i <;> simp [M, project, blocks, c, d] <;> ring

private def signals (a g : ℝ) (ij : u.I × v.I) (z : Space n × Space n) :=
  (√(√g) • u.X ij.1 + z.1, a • v.X ij.2 - correlated (√(1 - √g)) z)

private theorem projected_words (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1)
    (ij : u.I × v.I) (z : Space n × Space n) :
    let r := √(1 - √g)
    let B := (a / √(√g)) • v.X
    let M := blocks (fun i => ⇑(u.X i)) (fun j => ⇑(B j)) (1 + r, 1 - r) ij
    (project (d r) (c r) (M + blockNoise r z), project (d r) (-c r) (M + blockNoise r z)) =
      signals u v a g ij z := by
  intro r B M
  obtain ⟨ht, hr, he⟩ := conditions hg hg'
  obtain ⟨hu, hv⟩ := project_words u v u.X B hr ij
  rw [project_add, project_add, first_noise hr, second_noise hr, hu, hv, he]
  simp only [signals, B, Pi.smul_apply, smul_smul, mul_div_cancel₀ _ ht.ne', sub_eq_add_neg]

private theorem kernel_event (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1)
    (w : u.W × v.W) {s : Set (Space n × Space n)} (hs : MeasurableSet s) :
    SharedLabels.kernel u v a g w s = ∑ i, ∑ j,
      (ENNReal.ofReal ((u.q w.1).prob i) * ENNReal.ofReal ((v.q w.2).prob j)) *
        noises n (signals u v a g (i,j) ⁻¹' s) := by
  let r := √(1 - √g)
  let B := (a / √(√g)) • v.X
  let M := blocks (fun i => ⇑(u.X i)) (fun j => ⇑(B j)) (1 + r, 1 - r)
  let T := fun z : Pair.Space n => (project (d r) (c r) z, project (d r) (-c r) z)
  have hT : Measurable T := (measurable_project _ _).prodMk (measurable_project _ _)
  have hp := noise_preserving (n := n) (conditions hg hg').2.1
  change (InformationDerivative.output (ShiftLaw.mix (u.q w.1) (v.q w.2)) M).map T s = _
  rw [Measure.map_apply hT hs, output_apply _ _ (hT hs), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ShiftLaw.mix, ENNReal.ofReal_mul ((u.q _).nonneg _)]
  congr 1
  rw [← hp.map_eq, Measure.map_apply hp.measurable ((hT hs).preimage (by fun_prop))]
  congr 1
  ext z
  exact iff_of_eq (congrArg (· ∈ s) (projected_words u v a hg hg' (i,j) z))

end Signals

section Labels

private theorem lintegral_dist {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (p : Entropy.Law I) (f : I → ℝ≥0∞) :
    (∫⁻ i, f i ∂p.dist) = ∑ i, ENNReal.ofReal (p.prob i) * f i := by
  simp only [Entropy.Law.dist, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    tsum_fintype, smul_eq_mul]

private theorem regroup (f : ((u.W × u.I) × (v.W × v.I)) → ℝ≥0∞) :
    (∫⁻ w, f w ∂u.joint.dist.prod v.joint.dist) =
      ∫⁻ w, (∑ i, ∑ j, (ENNReal.ofReal ((u.q w.1).prob i) *
        ENNReal.ofReal ((v.q w.2).prob j)) * f ((w.1,i),(w.2,j))) ∂u.r.dist.prod v.r.dist := by
  rw [lintegral_prod _ (measurable_of_finite _).aemeasurable,
    lintegral_prod _ (measurable_of_finite _).aemeasurable]
  simp only [lintegral_dist, Fintype.sum_prod_type, Sender.joint,
    ENNReal.ofReal_mul (u.r.nonneg _), ENNReal.ofReal_mul (v.r.nonneg _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

/-- The projections before changing the first observation's units and
reflecting the second. -/
def projected (a g : ℝ) (w : Sample u v) :=
  ((w.1.1.1, √(√g) • u.X w.1.1.2 + w.2.1),
   (w.1.2.1, a • v.X w.1.2.2 - correlated (√(1 - √g)) w.2))

theorem measurable_projected (a g : ℝ) : Measurable (projected u v a g) := by
  have hx : Measurable u.X := measurable_of_finite _
  have hy : Measurable v.X := measurable_of_finite _
  unfold projected correlated
  fun_prop

/-- The grouped conditional kernels agree with the experiment drawing
both labels and words first, followed by two independent Gaussian vectors. -/
theorem observed_eq (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    SharedLabels.observed u v a g = (law u v).map (projected u v a g) := by
  let T := fun w : (u.W × v.W) × (Space n × Space n) => ((w.1.1,w.2.1),(w.1.2,w.2.2))
  have hm : Measurable T := by unfold T; fun_prop
  ext s hs
  rw [SharedLabels.observed, Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.map_apply (measurable_projected u v a g) hs, law,
    Measure.prod_apply ((measurable_projected u v a g) hs), regroup]
  apply lintegral_congr
  intro w
  exact kernel_event u v a hg hg' w ((hm hs).preimage measurable_prodMk_left)

end Labels

section Transform

private theorem kl_product_map {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure (E × F)) [IsProbabilityMeasure μ] {f f' : E → E} {h h' : F → F}
    (hf : Measurable f) (hh : Measurable h) (hf' : Measurable f') (hh' : Measurable h')
    (hl : Function.LeftInverse f' f) (hr : Function.LeftInverse h' h) :
    let ν := μ.map (Prod.map f h)
    klDiv ν (ν.fst.prod ν.snd) = klDiv μ (μ.fst.prod μ.snd) := by
  intro ν
  have he : ν.fst.prod ν.snd = (μ.fst.prod μ.snd).map (Prod.map f h) := by
    have hu : ν.fst = μ.fst.map f := by
      rw [show ν.fst = ν.map Prod.fst from rfl, show μ.fst = μ.map Prod.fst from rfl,
        Measure.map_map hf measurable_fst, show ν = μ.map (Prod.map f h) from rfl,
        Measure.map_map measurable_fst (hf.prodMap hh)]
      rfl
    have hv : ν.snd = μ.snd.map h := by
      rw [show ν.snd = ν.map Prod.snd from rfl, show μ.snd = μ.map Prod.snd from rfl,
        Measure.map_map hh measurable_snd, show ν = μ.map (Prod.map f h) from rfl,
        Measure.map_map measurable_snd (hf.prodMap hh)]
      rfl
    rw [hu, hv, Measure.map_prod_map _ _ hf hh]
  rw [he]
  refine le_antisymm (klDiv_map_le μ _ (hf.prodMap hh)) ?_
  have hi : Prod.map f' h' ∘ Prod.map f h = id := by
    funext w
    exact Prod.ext (hl w.1) (hr w.2)
  have hk := klDiv_map_le ν ((μ.fst.prod μ.snd).map (Prod.map f h)) (hf'.prodMap hh')
  unfold ν at hk
  rwa [Measure.map_map (hf'.prodMap hh') (hf.prodMap hh),
    Measure.map_map (hf'.prodMap hh') (hf.prodMap hh), hi, Measure.map_id, Measure.map_id] at hk

def stretch (t : ℝ) (z : u.W × Space n) := (z.1, t • z.2)

private theorem measurable_stretch (t : ℝ) : Measurable (stretch u t) := by
  unfold stretch
  fun_prop

private theorem unstretch {t : ℝ} (ht : t ≠ 0) :
    Function.LeftInverse (stretch u t⁻¹) (stretch u t) := by
  intro z
  simp [stretch, smul_smul, ht]

theorem center_eq (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    centerLaw u v a g = (SharedLabels.observed u v a g).map
      (Prod.map (stretch u (√(√g))) (stretch v (-1))) := by
  rw [observed_eq u v a hg hg', Measure.map_map
    ((measurable_stretch _ _).prodMap (measurable_stretch _ _)) (measurable_projected _ _ _ _)]
  unfold centerLaw
  congr 1
  funext w
  simp [projected, stretch, Sender.obs, Sender.mul, smul_add, smul_smul, ← sq,
    sq_sqrt (sqrt_nonneg g), sub_eq_add_neg, add_comm]

/-- Reflection is invertible, so the information for the positively
correlated pair is exactly the information in the kernel construction. -/
theorem center_kl (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    let ν := centerLaw u v a g
    let μ := SharedLabels.observed u v a g
    klDiv ν (ν.fst.prod ν.snd) = klDiv μ (μ.fst.prod μ.snd) := by
  dsimp only
  rw [center_eq u v a hg hg']
  exact kl_product_map _ (measurable_stretch _ _) (measurable_stretch _ _)
    (measurable_stretch _ _) (measurable_stretch _ _)
    (unstretch _ (conditions hg hg').1.ne') (unstretch _ (by norm_num))

end Transform

section Degrade

private abbrev sides (u v : Sender n) := u.joint.dist.prod v.joint.dist

private def turn (ρ : ℝ) (z : Space n × Space n) :=
  (correlated ρ z, √(1 - ρ^2) • z.1 - ρ • z.2)

private theorem turn_law {ρ : ℝ} (h : ρ ^ 2 ≤ 1) :
    MeasurePreserving (turn (n := n) ρ) (noises n) (noises n) := by
  have he : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by rw [sq_sqrt (sub_nonneg.mpr h)]; ring
  have hh : HasLaw (turn ρ) (noises n) (noises n) :=
    Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) he
  exact hh.measurePreserving (by unfold turn correlated; fun_prop)

private theorem turn_eq {ρ : ℝ} (h : ρ ^ 2 ≤ 1) (z : Space n × Space n) :
    correlated ρ (turn ρ z) = z.1 := by
  ext i
  simp [correlated, turn]
  linear_combination z.1 i * sq_sqrt (sub_nonneg.mpr h)

private def left (t ρ : ℝ) (w : Sample u v) :=
  u.obs t w.1.1 (correlated ρ w.2)

private def right (w : Sample u v) := v.obs 1 w.1.2 w.2.1

private theorem left_meas (t ρ : ℝ) : Measurable (left u v t ρ) := by
  have hx : Measurable u.X := measurable_of_finite _
  unfold left Sender.obs correlated
  fun_prop

private theorem right_meas : Measurable (right u v) := by
  have hy : Measurable v.X := measurable_of_finite _
  unfold right Sender.obs
  fun_prop

/-- Either observation can use the first Gaussian draw. For the degradation
argument we use it for the observation that receives no extra noise. -/
private theorem swap_noise (t : ℝ) {ρ : ℝ} (h : ρ ^ 2 ≤ 1) :
    (law u v).map (fun w => (u.obs t w.1.1 w.2.1, second u v ρ w)) =
      (law u v).map (fun w => (left u v t ρ w, right u v w)) := by
  have hm : MeasurePreserving (Prod.map id (turn ρ)) (law u v) (law u v) :=
    (MeasurePreserving.id (sides u v)).prod (turn_law h)
  let F := fun w => (left u v t ρ w, right u v w)
  have hf : Measurable F := (left_meas _ _ _ _).prodMk (right_meas _ _)
  have he : F ∘ (Prod.map id (turn ρ)) = fun w => (u.obs t w.1.1 w.2.1, second u v ρ w) := by
    funext w
    change (u.obs t w.1.1 (correlated ρ (turn ρ w.2)), _) = _
    rw [turn_eq h]
    rfl
  rw [← he, ← Measure.map_map hf hm.measurable, hm.map_eq]

private def reduced (a b : ℝ) (w : Sample u v × Space n) : Sample u v :=
  (w.1.1, w.1.2.1, a • w.1.2.2 + b • w.2)

private theorem reduce_law {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (reduced u v a b) ((law u v).prod (stdGaussian (Space n))) (law u v) := by
  let γ := stdGaussian (Space n)
  let μ := sides u v
  let rot := fun z : Space n × Space n => (a • z.1 + b • z.2, b • z.1 - a • z.2)
  have he : HasLaw rot (γ.prod γ) (γ.prod γ) :=
    Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) h
  have hs : MeasurePreserving (fun w : Space n × Space n => a • w.1 + b • w.2) (γ.prod γ) γ :=
    measurePreserving_fst.comp (he.measurePreserving (by unfold rot; fun_prop))
  have ha := measurePreserving_prodAssoc μ γ γ
  have hb := measurePreserving_prodAssoc (μ.prod γ) γ γ
  exact ha.comp (((MeasurePreserving.id (μ.prod γ)).prod hs).comp
    (hb.comp ((ha.symm MeasurableEquiv.prodAssoc).prod (MeasurePreserving.id γ))))


private def mi {E F : Type} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure (E × F)) :=
  klDiv μ (μ.fst.prod μ.snd)

private theorem mi_eq {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure Ω) {X : Ω → E} {Y : Ω → F} (hx : Measurable X) (hy : Measurable Y) :
    mi (μ.map (fun w => (X w, Y w))) = ScoreTest.info μ X Y := by
  rw [mi, Measure.fst_map_prodMk hx hy, Measure.snd_map_prodMk hx hy]
  rfl

private theorem degrade_kl {Ω Z E F : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure Ω) (γ : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {X : Ω → E} {Y : Ω → F} (hx : Measurable X) (hy : Measurable Y)
    {k : E × Z → E} (hk : Measurable k) :
    mi ((μ.prod γ).map (fun w => (k (X w.1, w.2), Y w.1))) ≤
      mi (μ.map (fun w => (X w, Y w))) := by
  have h₁ : Measurable (fun w : Ω × Z => X w.1) := hx.comp measurable_fst
  have h₂ : Measurable (fun w : Ω × Z => Y w.1) := hy.comp measurable_fst
  have ht : Measurable (fun w : Ω × Z => k (X w.1, w.2)) :=
    hk.comp (h₁.prodMk measurable_snd)
  have hi : IndepFun (fun w : Ω × Z => (Y w.1, X w.1)) Prod.snd (μ.prod γ) :=
    indepFun_prod (hy.prodMk hx) measurable_id
  rw [mi_eq _ ht h₂, ScoreTest.info_comm ht h₂]
  refine (ScoreTest.info_noise h₂ h₁ measurable_snd hi hk).trans_eq ?_
  rw [ScoreTest.info_comm h₂ h₁, ← mi_eq _ h₁ h₂]
  change mi ((μ.prod γ).map ((fun w => (X w, Y w)) ∘ Prod.fst)) = _
  rw [← Measure.map_map (hx.prodMk hy) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

private def addNoise (r : ℝ) (w : (u.W × Space n) × Space n) :=
  (w.1.1, w.1.2 + r • w.2)

private theorem parameters {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let r := √(1 - t)
    let ρ := √(t * (1 - t))
    let l := √(1 - ρ^2)
    r^2 ≤ 1 ∧ ρ^2 ≤ 1 ∧ 0 < l ∧ (t / l)^2 + (r / l)^2 = 1 := by
  intro r ρ l
  have hr : r ^ 2 = 1 - t := sq_sqrt (sub_nonneg.mpr ht')
  have hs : ρ ^ 2 = t * (1 - t) := sq_sqrt (mul_nonneg ht (sub_nonneg.mpr ht'))
  have hρ : ρ ^ 2 < 1 := by nlinarith [sq_nonneg (t - 1/2)]
  have hl : 0 < l := sqrt_pos.mpr (sub_pos.mpr hρ)
  have he : l ^ 2 = 1 - ρ ^ 2 := sq_sqrt (sub_nonneg.mpr hρ.le)
  refine ⟨by linarith, hρ.le, hl, ?_⟩
  rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), one_mul, he, hs, hr]
  ring

private theorem left_reduced {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (w : Sample u v × Space n) :
    let r := √(1 - t)
    let ρ := √(t * (1 - t))
    let l := √(1 - ρ^2)
    left u v 1 ρ (reduced u v (t/l) (r/l) w) =
      addNoise u r (left u v t r w.1, w.2) := by
  intro r ρ l
  have hρ : ρ = √t * r := sqrt_mul ht (1-t)
  have hl : 0 < l := (parameters ht ht').2.2.1
  change (w.1.1.1.1, u.X w.1.1.1.2 + √1 • (ρ • w.1.2.1 +
    l • ((t/l) • w.1.2.2 + (r/l) • w.2))) =
    (w.1.1.1.1, (u.X w.1.1.1.2 + √t • (r • w.1.2.1 + √(1-r^2) • w.1.2.2)) + r • w.2)
  have hr : 1 - r ^ 2 = t := by unfold r; rw [sq_sqrt (sub_nonneg.mpr ht')]; ring
  rw [sqrt_one, one_smul, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hl.ne',
    mul_div_cancel₀ _ hl.ne', smul_add, smul_smul, smul_smul, ← hρ, hr, ← sq, sq_sqrt ht]
  simp only [add_assoc]


private theorem unit_after_noise {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let r := √(1 - t)
    let ρ := √(t * (1 - t))
    unitLaw u v ρ = ((law u v).prod (stdGaussian (Space n))).map
      (fun w => (addNoise u r (left u v t r w.1, w.2), right u v w.1)) := by
  intro r ρ
  obtain ⟨_, hρ, _, hs⟩ := parameters ht ht'
  have hm := reduce_law u v hs
  let F := fun w => (left u v 1 ρ w, right u v w)
  have hf : Measurable F := (left_meas _ _ _ _).prodMk (right_meas _ _)
  calc
    _ = (law u v).map F := swap_noise u v 1 hρ
    _ = _ := by
      conv_lhs => rw [← hm.map_eq, Measure.map_map hf hm.measurable]
      congr 1
      funext w
      exact Prod.ext (left_reduced u v ht ht' w) rfl

private theorem unit_dpi {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mi (unitLaw u v (√(t * (1 - t)))) ≤
      mi ((law u v).map (fun w => (u.obs t w.1.1 w.2.1, second u v (√(1 - t)) w))) := by
  have he := unit_after_noise u v ht ht'
  dsimp only at he
  rw [he, swap_noise _ _ _ (parameters ht ht').1]
  apply degrade_kl _ _ (left_meas u v _ _) (right_meas u v) (k := addNoise u _)
  unfold addNoise
  fun_prop

end Degrade

/-- After adding independent Gaussian noise to the first observation,
the two unit-variance noises have correlation √(√g(1−√g)). -/
theorem unit_le {a g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    let ν := unitLaw (u.mul (√g)) (v.mul (-a)) (√(√g * (1 - √g)))
    let μ := SharedLabels.observed u v a g
    klDiv ν (ν.fst.prod ν.snd) ≤ klDiv μ (μ.fst.prod μ.snd) := by
  have ht : √g ≤ 1 := by nlinarith [sq_sqrt (show 0 ≤ g by linarith)]
  exact (unit_dpi (u.mul (√g)) (v.mul (-a)) (sqrt_nonneg _) ht).trans_eq
    (center_kl u v a hg hg')

instance centerLaw_probability (a g : ℝ) : IsProbabilityMeasure (centerLaw u v a g) := by
  have hx : Measurable u.X := measurable_of_finite _
  have hy : Measurable v.X := measurable_of_finite _
  unfold centerLaw
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  simp only [Sender.obs, Sender.mul, Pi.smul_apply, correlated]
  fun_prop

/-- The measured information for the positively correlated noise pair
is exactly the finite average of the shared term at offset zero. -/
theorem center_shared (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    let M := centerLaw u v a g
    klDiv M (M.fst.prod M.snd) ≠ ∞ ∧ (klDiv M (M.fst.prod M.snd)).toReal =
      ∑ i, u.r.prob i * ∑ j, v.r.prob j *
        PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g 0 := by
  dsimp only
  rw [center_kl u v a hg hg']
  exact SharedLabels.kl_observed_at u v a hg hg'

/-- The same average budgets the information used in the two unit-noise
score tests. The second word has the reflected signed gain. -/
theorem unit_shared (a : ℝ) {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    let U := u.mul (√g)
    let V := v.mul (-a)
    let I := ScoreTest.info (law U V) (first U V) (second U V (√(√g * (1 - √g))))
    I ≠ ∞ ∧ I.toReal ≤ ∑ i, u.r.prob i * ∑ j, v.r.prob j *
      PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g 0 := by
  obtain ⟨hf, he⟩ := SharedLabels.kl_observed_at u v a hg hg'
  have hu := (unitInfo_eq _ _ _).trans_le (unit_le u v (a := a) hg hg')
  exact ⟨ne_top_of_le_ne_top hf hu, (ENNReal.toReal_mono hf hu).trans_eq he⟩

end Letters.SharedNoise
