import Six.NoisyDisclosure
import Six.FineBlockDrop
import Letters.GaussianBlock
import Six.Comparison
import Six.LabelKernel
import Six.FineInformation
import Six.FineTrial
import Six.FineBlockWord

/-! Average the fine-label inequality over a continuous pilot. The
conditional word uses the posterior law of the unobserved coordinates.
Coincident letters can be represented by one symbol. -/

noncomputable section

namespace Six.PilotCharge
open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw Letters.InformationDerivative
open Six.Label Six.Comparison Six.FineInformation
open MeasureTheory ProbabilityTheory Real Finset

variable {n : ℕ} (x : Word n)

/-- Two complementary coordinate maps for one input. The code only
indexes the values of the second coordinate map, without choosing a
new letter at the receiver. -/
structure Design where
  dimK : ℕ
  dimV : ℕ
  count : ℕ
  pilot : Space n →ₗ[ℝ] Space dimK
  part : Space n →ₗ[ℝ] Space dimV
  dims : dimK + dimV = n
  orthogonal : ∀ u, ‖pilot u‖^2 + ‖part u‖^2 = ‖u‖^2
  code : x.I → Fin count
  symbol : Fin count → Space dimV
  unique : Function.Injective symbol
  signal : ∀ i, symbol (code i) = part (x.X i)
  basis : OrthonormalBasis (Fin dimV) ℝ (Space dimV)
  Q : Fin dimV → ℝ

variable (k : Constants) (d : Design x)

def centers := units (√k.θ) (fun i => d.pilot (x.X i))

def law := output x.p (centers x k d)

instance pilot_probability : IsProbabilityMeasure (law x k d) :=
  output_probability _ _

def prior (y : Space d.dimK) := pilotPrior x.p (centers x k d) d.code y

abbrev conditional (y : Space d.dimK) : Word d.dimV where
  I := Fin d.count
  p := prior x k d y
  X := center (prior x k d y) d.symbol
  centered := by
    simp only [center,smul_sub,sum_sub_distrib,← sum_smul,(prior x k d y).total,one_smul,sub_self]

abbrev Labels := ∀ y, Split (prior x k d y) (Fin (Fintype.card (Fin d.count)+1))

variable (s : Labels x k d)

def inputInfo (y : Space d.dimK) := (s y).inputInfo

def outputInfo (t : ℝ) (y : Space d.dimK) := (s y).outputInfo (units (√t) d.symbol)

def cleanPrior (y : Space d.dimK) :=
  pilotPrior x.p (fun i => d.pilot (x.X i)) d.code y

def cleanLaw := output x.p (fun i => d.pilot (x.X i))

instance clean_probability : IsProbabilityMeasure (cleanLaw x d) :=
  output_probability _ _

/-- Difference of conditional entropies for the late and early reading. -/
def bonus (t : ℝ) :=
  (∫ y, gaussian (units (√t) d.symbol) (cleanPrior x d y).prob ∂cleanLaw x d) -
  (∫ y, gaussian (units (√t) d.symbol) (prior x k d y).prob ∂law x k d)

def bU (t : ℝ) :=
  (∫ y, outputInfo x k d s t y ∂law x k d) + 2 * bonus x k d t

def deviation (t : ℝ) (y : Space d.dimK) :=
  FineBlock.condD d.basis (conditional x k d y) (s y) d.Q t

theorem centered_info (y : Space d.dimK) (t : ℝ) {α : Type} [Fintype α]
    (l : Split (prior x k d y) α) :
    l.outputInfo (units (√t) (conditional x k d y).X) =
    l.outputInfo (units (√t) d.symbol) := by
  let m := (√t)⁻¹ • (∑ i, (prior x k d y).prob i • d.symbol i)
  have he : units (√t) (conditional x k d y).X =
      fun i => units (√t) d.symbol i - m := by
    funext i
    exact smul_sub _ _ _
  rw [he]
  simp only [Split.outputInfo,gaussian_eq,entropy_sub]

theorem centered_optimal {y : Space d.dimK} {r δ : ℝ}
    (ho : (s y).Optimal (units (√r) d.symbol) (1+δ)) :
    (s y).Optimal (units (√r) (conditional x k d y).X) (1+δ) := by
  intro β _ l
  rw [centered_info, centered_info]
  exact ho l

/-- A common finite label alphabet for all pilot outputs. -/
theorem select (r δ : ℝ) :
    ∃ s : Labels x k d, Measurable (fun y => (s y).weight.prob) ∧
      Measurable (fun y a => ((s y).post a).prob) ∧
      ∀ y, (s y).Optimal (units (√r) d.symbol) (1+δ) := by
  have hm : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  obtain ⟨S,hW,hQ,hO,_⟩ :=
    exists_measurable_optimal (units (√r) d.symbol) (1+δ) (prior x k d) hm
  exact ⟨S,hW,hQ,hO⟩

/-- The measured label and its uniform heat choices. -/
structure Record (v : Reference) (i j : Row) where
  r : ℝ
  δ : ℝ
  ξ : ℝ
  W : ℝ
  r_pos : 0 < r
  r_small : r < 1/8
  δ_pos : 0 < δ
  ξ_pos : 0 < ξ
  ξ_small : ξ < 1
  W_large : 1 ≤ W
  label : lossK r δ ξ * W ≤ k.label
  small : v.g*v.r ≤ r/2
  private_nonnegative : 0 ≤ v.g*v.r
  coord : ∀ l, d.Q l = 0 ∨ d.Q l = v.g*v.r
  measurable_weight : Measurable (fun y => (s y).weight.prob)
  measurable_post : Measurable (fun y a => ((s y).post a).prob)
  optimal : ∀ y, (s y).Optimal (units (√r) d.symbol) (1+δ)
  input : i.info = ∫ y, inputInfo x k d s y ∂law x k d
  clean : (∫ y, outputInfo x k d s 1 y ∂law x k d) ≤ i.bU
  drop : (∫ y, outputInfo x k d s 1 y ∂law x k d) -
      (∫ y, outputInfo x k d s (1+ξ) y ∂law x k d) ≤ i.J
  warm : (∫ y, deviation x k d s r y ∂law x k d) ≤ W*residual v i j

theorem integrable_avg {Ω ι α : Type} [MeasurableSpace Ω] [Fintype ι] [Fintype α]
    {p : Ω → Law ι} (S : ∀ y, Split (p y) α) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hw : Measurable (fun y => (S y).weight.prob))
    (hpost : Measurable (fun y a => ((S y).post a).prob))
    {F : (ι → ℝ) → ℝ} (hf : ContinuousOn F (FiniteLabels.laws ι)) :
    Integrable (fun y => ∑ a, (S y).weight.prob a * F ((S y).post a).prob) μ := by
  apply integrable_finsetSum
  intro a _
  have hi := integrable_posterior μ (fun y => (S y).post a)
    ((measurable_pi_apply a).comp hpost) hf
  have hw' : Measurable fun y => (S y).weight.prob a := (measurable_pi_apply a).comp hw
  refine hi.norm.mono' (hw'.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with y
  have hle : (S y).weight.prob a ≤ 1 := by
    rw [← (S y).weight.total]
    exact single_le_sum (fun b _ => (S y).weight.nonneg b) (mem_univ a)
  rw [norm_mul, Real.norm_of_nonneg ((S y).weight.nonneg a)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

variable {v : Reference} {i j : Row}

theorem integrable_input (h : Record x k d s v i j) :
    Integrable (inputInfo x k d s) (law x k d) := by
  have hm : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  have hp := integrable_posterior (law x k d) (prior x k d) hm continuous_disc.continuousOn
  have hq := integrable_avg s (law x k d) h.measurable_weight h.measurable_post
    continuous_disc.continuousOn
  exact (hp.sub hq).const_mul 2

theorem integrable_outputInfo (h : Record x k d s v i j) (t : ℝ) :
    Integrable (outputInfo x k d s t) (law x k d) := by
  have hm : Measurable (fun y => (prior x k d y).prob) :=
    (pilotPrior_continuous x.p (centers x k d) d.code).measurable
  have hc := FiniteLabels.continuousOn_entropy (units (√t) d.symbol)
  have hp := integrable_posterior (law x k d) (prior x k d) hm hc
  have hq := integrable_avg s (law x k d) h.measurable_weight h.measurable_post hc
  exact (hp.sub hq).const_mul 2

/-- Row data outside the information charge and the measured finite
distribution from which to compute it. -/
structure Facts (k : Constants) (v : Reference) (f : Frame) (i j : Row) (x : Word n) : Prop
    where
  second : i.Y ≤ secondRef v f i j - i.Dplus - j.Dplus - i.Dstar +
    i.info + j.bU + i.err
  clean : i.O = cleanRef v f i - i.Dplus + i.eB - i.D₁ + i.bU
  residual₁ : i.D₁ ≤ k.res*residual v i j
  err : v.a*i.err ≤ 2*v.a*k.θ*f.B + k.fine*√(√v.g)*
    ((i.J+residual v i j+i.R)+(j.J+residual v i j+j.R)+v.g*f.B)
  data : ∃ (d : Design x) (s : Labels x k d), Nonempty (Record x k d s v i j)
  gain : 0 < v.g

open scoped RealInnerProductSpace

/-- Divergence as a continuous functional of the finite posterior, even
at vanishing weights. The translation by the posterior mean only
affects the second moments. -/
def classD (t : ℝ) (p : Fin d.count → ℝ) :=
  let center := ∑ a, p a • d.symbol a
  (∑ l, (log (d.Q l+t) +
      ((∑ a, p a * ⟪d.basis l,d.symbol a - center⟫^2)+t)/(d.Q l+t) - 1)) -
    (2 * gaussian (FineDiagonal.centers d.basis d.symbol (fun _ => t)) p +
      (∑ _l : Fin d.dimV, log t) -
      (Module.finrank ℝ (Space d.dimV) : ℝ)*(1+log (2*π)))

theorem classD_cont (t : ℝ) : ContinuousOn (classD x d t) (FiniteLabels.laws (Fin d.count)) := by
  unfold classD
  apply ContinuousOn.sub
  · let U (p : Fin d.count → ℝ) := ∑ a, p a • d.symbol a
    have hu : Continuous U := continuous_finsetSum _ fun a _ =>
      (continuous_apply a).smul continuous_const
    have he (l : Fin d.dimV) :
        Continuous (fun p : Fin d.count → ℝ => ∑ a, p a * ⟪d.basis l,d.symbol a - U p⟫^2) :=
      continuous_finsetSum _ fun a _ => (continuous_apply a).mul
        ((continuous_const.inner (continuous_const.sub hu)).pow 2)
    have hsum : Continuous (fun p : Fin d.count → ℝ => ∑ l, (log (d.Q l+t) +
        ((∑ a, p a * ⟪d.basis l,d.symbol a - U p⟫^2)+t)/(d.Q l+t) - 1)) :=
      continuous_finsetSum _ fun l _ =>
        (continuous_const.add (((he l).add continuous_const).div_const _)).sub continuous_const
    exact hsum.continuousOn
  · exact ((continuousOn_const.mul (FiniteLabels.continuousOn_entropy _)).add
      continuousOn_const).sub continuousOn_const

theorem classD_eq (t : ℝ) (y : Space d.dimK) (a : Fin (Fintype.card (Fin d.count)+1)) :
    let w := conditional x k d y
    HeatBlocks.D d.basis (w.fiber (s y) a).p (w.fiber (s y) a).X d.Q (fun _ => t) =
      classD x d t ((s y).post a).prob := by
  intro w
  let p := (s y).post a
  let u := ∑ i, p.prob i • d.symbol i
  have he : (w.fiber (s y) a).X = fun i => d.symbol i - u := by
    funext l
    simp only [w,conditional,Word.fiber,Word.μ,center,smul_sub,sum_sub_distrib,
      ← sum_smul,((s y).post a).total,one_smul,u,p]
    abel
  have hs : FineDiagonal.centers d.basis (w.fiber (s y) a).X (fun _ => t) =
      fun i => FineDiagonal.centers d.basis d.symbol (fun _ => t) i -
        FineRotation.diag d.basis (fun _ => (√t)⁻¹) u := by
    funext i
    unfold FineDiagonal.centers
    rw [he]
    exact map_sub _ _ _
  unfold HeatBlocks.D HeatBlocks.H
  rw [hs]
  erw [entropy_sub p (FineDiagonal.centers d.basis d.symbol (fun _ => t))
    (FineRotation.diag d.basis (fun _ => (√t)⁻¹) u)]
  simp only [HeatBlocks.energy,he,classD,gaussian_eq]
  rfl

theorem integrable_deviation (h : Record x k d s v i j) (t : ℝ) :
    Integrable (deviation x k d s t) (law x k d) := by
  have hd := integrable_avg s (law x k d) h.measurable_weight h.measurable_post
    (classD_cont x d t)
  have he (y : Space d.dimK) : deviation x k d s t y =
      ∑ a, (s y).weight.prob a * classD x d t ((s y).post a).prob :=
    by
      unfold deviation FineBlock.condD
      apply sum_congr rfl
      intro a _
      exact congrArg ((s y).weight.prob a * ·) (classD_eq x k d s t y a)
  exact (show deviation x k d s t = _ from funext he).symm ▸ hd

/-- Average the posterior losses with a single coefficient independent
of the value of the pilot. The difference in the two output informations
is at most the loss J by degradation of the pilot. -/
theorem charge (h : Record x k d s v i j) (hg : 0 < v.g)
    (hp : ∀ y, inputInfo x k d s y - outputInfo x k d s 1 y ≤
        lossK h.r h.δ h.ξ * (outputInfo x k d s 1 y - outputInfo x k d s (1+h.ξ) y +
          deviation x k d s h.r y)) :
    i.info ≤ i.bU + k.label*(i.J+residual v i j) := by
  have hh := integrable_input x k d s h
  have h1 := integrable_outputInfo x k d s h 1
  have h2 := integrable_outputInfo x k d s h (1+h.ξ)
  have hD := integrable_deviation x k d s h h.r
  have hi := integral_mono (hh.sub h1) (((h1.sub h2).fun_add hD).const_mul
    (lossK h.r h.δ h.ξ)) hp
  have h12 : Integrable (fun y => outputInfo x k d s 1 y - outputInfo x k d s (1+h.ξ) y)
      (law x k d) := h1.sub h2
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hh h1, integral_const_mul, integral_add h12 hD,
    integral_sub h1 h2, ← h.input] at hi
  have hpre := add_le_add h.drop h.warm
  have hw : i.J + h.W * residual v i j ≤ h.W * (i.J+residual v i j) := by
    linarith only [mul_le_mul_of_nonneg_right h.W_large i.hJ]
  have hl := mul_le_mul_of_nonneg_left (hpre.trans hw) (lossK_pos h.r_pos h.δ_pos h.ξ_pos).le
  have hq := mul_le_mul_of_nonneg_right h.label (add_nonneg i.hJ (residual_nonneg v i j hg))
  linarith only [hi,h.clean,hl,hq]

theorem fiber_loss (h : Record x k d s v i j) (y : Space d.dimK) :
    inputInfo x k d s y - outputInfo x k d s 1 y ≤
        lossK h.r h.δ h.ξ * (outputInfo x k d s 1 y - outputInfo x k d s (1+h.ξ) y +
          deviation x k d s h.r y) := by
  have hq : v.g*v.r ≤ 1 := by linarith only [h.small,h.r_small]
  have hQ (l : Fin d.dimV) : 0 ≤ d.Q l := by
    rcases h.coord l with he|he <;> rw [he]
    · exact h.private_nonnegative
  have hQ' (l : Fin d.dimV) : d.Q l ≤ 1 := by
    rcases h.coord l with he|he <;> rw [he]
    · exact zero_le_one
    · exact hq
  have hp := FineBlock.word_loss d.basis (conditional x k d y) (s y) d.Q
    (centered_optimal x k d s (h.optimal y)) hQ hQ' h.r_pos h.r_small h.δ_pos
    h.ξ_pos h.ξ_small
  rw [centered_info x k d y 1 (s y), centered_info x k d y (1+h.ξ) (s y)] at hp
  exact hp

theorem estimates_of_record (k : Constants) (v : Reference) (f : Frame) (i j : Row)
    (x : Word n) (d : Design x) (s : Labels x k d) (h : Record x k d s v i j)
    (hf : i.Y ≤ fullRef v f i j - i.D)
    (hs : i.Y ≤ secondRef v f i j - i.Dplus - j.Dplus - i.Dstar +
       i.info + j.bU + i.err)
    (hc : i.O = cleanRef v f i - i.Dplus + i.eB - i.D₁ + i.bU)
    (hr : i.D₁ ≤ k.res*residual v i j)
    (he : v.a*i.err ≤ 2*v.a*k.θ*f.B + k.fine*√(√v.g)*
       ((i.J+residual v i j+i.R)+(j.J+residual v i j+j.R)+v.g*f.B))
    (hg : 0 < v.g) : OtherEstimates k v f i j :=
  ⟨⟨hf,hs,hc,hr,he⟩, charge x k d s h hg (fiber_loss x k d s h)⟩

theorem estimates (k : Constants) (v : Reference) (f : Frame) (i j : Row) (x : Word n)
    (h : Facts k v f i j x) (hf : i.Y ≤ fullRef v f i j - i.D) :
    OtherEstimates k v f i j := by
  obtain ⟨d,s,⟨hs⟩⟩ := h.data
  exact estimates_of_record k v f i j x d s hs hf h.second h.clean h.residual₁ h.err h.gain

section Refinement
open scoped ENNReal ProbabilityTheory
open GaussianInputs

variable {ι : Type} [Fintype ι] {m : ℕ} (p : Law ι) (z : ι → Space m)

private theorem test_atom (f : Space m → ℝ) (i : ι) :
    (∫ y, atom p z i y * f y) =
      p.prob i * ∫ w, f (z i + w) ∂stdGaussian (Space m) := by
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    integral_withDensity_eq_integral_toReal_smul
      (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul, ← integral_add_left_eq_self (fun y => atom p z i y * f y) (z i)]
  simp only [GaussianBlock.atom_eq,add_sub_cancel_left,
    ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le, smul_eq_mul, mul_assoc]

private theorem test_prior {α : Type} [Fintype α] [DecidableEq α] (c : ι → α)
    (a : α) {f : Space m → ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    (∫ y, (pilotPrior p z c y).prob a * f y ∂output p z) =
    ∑ i, if c i = a then p.prob i * ∫ w, f (z i + w) ∂stdGaussian (Space m) else 0 := by
  rw [integral_output]
  simp_rw [← mul_assoc, pilotPrior_joint, sum_mul]
  have hi (i : ι) : Integrable (fun y => (if c i = a then atom p z i y else 0) * f y) := by
    split_ifs
    · have ha := integrable_atom p z i
      refine ha.mono' (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, Real.norm_of_nonneg (atom_nonneg p z i y)]
      exact mul_le_of_le_one_right (atom_nonneg p z i y) (hb y)
    · simp
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · exact test_atom p z f i
  · simp

private def degrade (θ : ℝ) (w : Space m × Space m) := √θ • w.1 + w.2

private theorem degrade_meas (θ : ℝ) : Measurable (degrade (m := m) θ) :=
  (measurable_fst.const_smul (√θ)).add measurable_snd

private theorem degrade_noise {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1) :
    ((stdGaussian (Space m)).prod (normal m (1-θ))).map (degrade θ) =
    stdGaussian (Space m) := by
  have hn : normal m 1 = stdGaussian (Space m) := by simp [normal]
  have ha := scale (n := m) (√θ) zero_le_one
  rw [sq_sqrt hθ, mul_one, hn] at ha
  have hb := mix_law (n := m) 1 hθ (sub_nonneg.mpr ht)
  rw [one_pow,one_mul,add_sub_cancel,hn] at hb
  have h := (hb.comp (ha.prod (MeasurePreserving.id (normal m (1-θ))))).map_eq
  refine Eq.trans ?_ h
  congr 1
  funext u
  change _ = √θ • u.1 + (1 : ℝ) • u.2
  rw [one_smul]
  rfl

private theorem test_degrade {α : Type} [Fintype α] [DecidableEq α] (c : ι → α)
    (a : α) {f : Space m → ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) :
    let w := units (√θ) z
    (∫ y, (pilotPrior p z c y).prob a * f y ∂output p z) =
    ∫ yz, (pilotPrior p w c yz.1).prob a * f (degrade θ yz)
      ∂(output p w).prod (normal m (1-θ)) := by
  intro w
  let ν := normal m (1-θ)
  let F (y : Space m) := ∫ u, f (degrade θ (y,u)) ∂ν
  have hm := hf.comp (degrade_meas (m := m) θ)
  have hF : Measurable F := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hbF (y : Space m) : ‖F y‖ ≤ 1 :=
    norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun u => hb (degrade θ (y,u)))
      |>.trans (by simp)
  have : IsProbabilityMeasure (output p w) := output_probability _ _
  have hp : Measurable (fun yz : Space m × Space m => (pilotPrior p w c yz.1).prob a) :=
    ((measurable_pi_apply a).comp (pilotPrior_continuous p w c).measurable).comp measurable_fst
  have hi : Integrable (fun yz => (pilotPrior p w c yz.1).prob a * f (degrade θ yz))
      ((output p w).prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' (hp.mul hm).aestronglyMeasurable ?_
    filter_upwards with yz
    let l := pilotPrior p w c yz.1
    rw [norm_mul, Real.norm_of_nonneg (l.nonneg a)]
    refine (mul_le_of_le_one_right (l.nonneg a) (hb _)).trans ?_
    change l.prob a ≤ 1
    rw [← l.total]
    exact single_le_sum (fun i _ => l.nonneg i) (mem_univ a)
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul]
  rw [test_prior p z c a hf hb, test_prior p w c a hF hbF]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · have hh : Measurable (fun t => f (z i + t)) := hf.comp (measurable_const.add measurable_id)
    have h := integral_map (degrade_meas (m := m) θ).aemeasurable hh.aestronglyMeasurable
      (μ := (stdGaussian (Space m)).prod ν)
    have hi' : Integrable (fun t => f (z i + degrade θ t)) ((stdGaussian (Space m)).prod ν) :=
      (integrable_const (1 : ℝ)).mono' (hh.comp (degrade_meas θ)).aestronglyMeasurable
        (ae_of_all _ fun t => hb _)
    rw [degrade_noise hθ.le ht, integral_prod _ hi'] at h
    rw [h]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    unfold F
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [degrade,w,units,smul_add,smul_inv_smul₀ (sqrt_pos.mpr hθ).ne',add_assoc]
  · rfl

private theorem degrade_law {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) :
    ((output p (units (√θ) z)).prod (normal m (1-θ))).map (degrade θ) = output p z := by
  let μ := (output p (units (√θ) z)).prod (normal m (1-θ))
  have : IsProbabilityMeasure (output p (units (√θ) z)) := output_probability _ _
  have : IsProbabilityMeasure (output p z) := output_probability _ _
  ext A hA
  have hf : Measurable (A.indicator (1 : Space m → ℝ)) := measurable_const.indicator hA
  have hb (y : Space m) : ‖A.indicator (1 : Space m → ℝ) y‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ y).trans (by simp)
  have he := test_degrade p z (fun _ => ()) () hf hb hθ ht
  have hu (w : ι → Space m) (y : Space m) :
      (pilotPrior p w (fun _ => ()) y).prob () = 1 := by
    simpa only [Fintype.sum_unique] using (pilotPrior p w (fun _ => ()) y).total
  simp only [hu,one_mul] at he
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map (degrade θ)).real A = (output p z).real A
  rw [← integral_indicator_one hA, ← integral_indicator_one hA,
    integral_map (degrade_meas θ).aemeasurable hf.aestronglyMeasurable]
  exact he.symm

set_option maxHeartbeats 600000 in
private theorem integral_prob {α : Type} [Fintype α] [DecidableEq α] (c : ι → α)
    (a : α) {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) :
    let w := units (√θ) z
    letI : IsProbabilityMeasure (output p w) := output_probability _ _
    let μ := (output p w).prod (normal m (1-θ))
    let κ := condDistrib Prod.fst (degrade θ) μ
    ∀ᵐ u ∂output p z, (∫ y, (pilotPrior p w c y).prob a ∂κ u) =
      (pilotPrior p z c u).prob a := by
  intro w μ κ
  let : IsProbabilityMeasure (output p w) := output_probability _ _
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let : IsMarkovKernel κ := by unfold κ; infer_instance
  let P (y : Space m) := (pilotPrior p w c y).prob a
  let R (y : Space m) := (pilotPrior p z c y).prob a
  have : IsProbabilityMeasure (output p z) := output_probability _ _
  have hP : Measurable P := (measurable_pi_apply a).comp (pilotPrior_continuous p w c).measurable
  have hR : Measurable R := (measurable_pi_apply a).comp (pilotPrior_continuous p z c).measurable
  have hb (l : Law α) : ‖l.prob a‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (l.nonneg a), ← l.total]
    exact single_le_sum (fun i _ => l.nonneg i) (mem_univ a)
  have he : μ.map (degrade θ) = output p z := degrade_law p z hθ ht
  have hp := compProd_map_condDistrib (μ := μ) (degrade_meas θ).aemeasurable
    measurable_fst.aemeasurable
  rw [he] at hp
  have hi : Integrable (fun u => ∫ y, P y ∂κ u) (output p z) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hP.stronglyMeasurable.integral_kernel.aestronglyMeasurable) ?_
    filter_upwards with u
    exact (norm_integral_le_of_norm_le_const (C := 1)
      (ae_of_all _ fun y => hb (pilotPrior p w c y))).trans (by simp)
  have hj : Integrable R (output p z) :=
    (integrable_const (1 : ℝ)).mono' hR.aestronglyMeasurable
      (ae_of_all _ fun y => hb (pilotPrior p z c y))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hi.integrableOn)
    (fun _ _ _ => hj.integrableOn) ?_
  intro A hA _
  let f := A.indicator (1 : Space m → ℝ)
  have hf : Measurable f := measurable_const.indicator hA
  have hb' (y : Space m) : ‖f y‖ ≤ 1 := (norm_indicator_le_norm_self _ y).trans (by simp)
  have h := test_degrade p z c a hf hb' hθ ht
  let G (t : Space m × Space m) := P t.2 * f t.1
  have hG : Measurable G := (hP.comp measurable_snd).mul (hf.comp measurable_fst)
  have hiG : Integrable G ((output p z) ⊗ₘ κ) := by
    refine (integrable_const (1 : ℝ)).mono' hG.aestronglyMeasurable ?_
    filter_upwards with t
    unfold G
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb (pilotPrior p w c t.2))).trans (hb' _)
  have hI := Measure.integral_compProd hiG
  change (output p z) ⊗ₘ κ = _ at hp
  rw [hp,integral_map ((degrade_meas θ).prodMk measurable_fst).aemeasurable
    hG.aestronglyMeasurable] at hI
  have ht' : (∫ u, R u * f u ∂output p z) =
      ∫ u, (∫ y, P y ∂κ u) * f u ∂output p z := by
    simp_rw [← integral_mul_const]
    exact h.trans hI
  rw [← integral_indicator hA, ← integral_indicator hA]
  have mul_ind (g : Space m → ℝ) (u : Space m) : g u * f u = A.indicator g u := by
    by_cases h : u ∈ A <;> simp [h,f]
  simp_rw [mul_ind R, mul_ind (fun u => ∫ y, P y ∂κ u)] at ht'
  exact ht'.symm

set_option maxHeartbeats 600000 in
/-- The later pilot gives a mixture of early-pilot posteriors, with the
same mixture kernel for every code symbol. -/
theorem refinement (hθ : 0 < k.θ) :
    ∃ κ : Kernel (Space d.dimK) (Space d.dimK), IsMarkovKernel κ ∧
      (κ ∘ₘ cleanLaw x d) = law x k d ∧
      ∀ᵐ u ∂cleanLaw x d, ∀ i, (∫ y, (prior x k d y).prob i ∂κ u) =
        (cleanPrior x d u).prob i := by
  let μ := (law x k d).prod (normal d.dimK (1-k.θ))
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let κ := condDistrib Prod.fst (degrade k.θ) μ
  refine ⟨κ,inferInstance,?_,ae_all_iff.mpr fun i => integral_prob x.p
    (fun l => d.pilot (x.X l)) d.code i hθ k.θ_le⟩
  have he : μ.map (degrade k.θ) = cleanLaw x d :=
    degrade_law x.p (fun l => d.pilot (x.X l)) hθ k.θ_le
  have ha := condDistrib_comp_map (μ := μ) (degrade_meas k.θ).aemeasurable
    measurable_fst.aemeasurable
  rw [he, ← Measure.fst, show μ.fst = law x k d from Measure.fst_prod] at ha
  exact ha

end Refinement

end Six.PilotCharge

/-! Conditional information about the mean of a fine label. A finite
posterior kernel draws the label and letter together. An independent
Gaussian degrades the early pilot to the terminal reading. -/

noncomputable section

namespace Six.PilotCharge

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  GaussianInputs Real Finset Six.Label Six.Comparison
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)

abbrev LabelIndex := Fin (Fintype.card (Fin d.count)+1)
abbrev Tag := Space d.dimK × LabelIndex x d

def jointLabel (y : Space d.dimK) : Law (LabelIndex x d × Fin d.count) where
  prob ai := (s y).weight.prob ai.1 * ((s y).post ai.1).prob ai.2
  nonneg ai := mul_nonneg ((s y).weight.nonneg _) (((s y).post _).nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Law.total, mul_one]

theorem jointLabel_snd (y : Space d.dimK) (l : Fin d.count) :
    (∑ a, (jointLabel x k d s y).prob (a,l)) = (prior x k d y).prob l :=
  (s y).mix l

theorem jointLabel_fst (y : Space d.dimK) (a : LabelIndex x d) :
    (∑ l, (jointLabel x k d s y).prob (a,l)) = (s y).weight.prob a := by
  simp only [jointLabel, ← mul_sum, Law.total, mul_one]

def tagMean (u : Tag x d) := ∑ l, ((s u.1).post u.2).prob l • d.symbol l

variable {v : Reference} {i j : Row} (h : Record x k d s v i j)

include h in
theorem tagMean_meas : Measurable (tagMean x k d s) := by
  apply measurable_from_prod_countable_left
  intro a
  exact Finset.measurable_fun_sum _ fun l _ =>
    ((measurable_pi_apply l).comp ((measurable_pi_apply a).comp h.measurable_post)).smul
      measurable_const

def weights (h : Record x k d s v i j) : Kernel (Space d.dimK) (LabelIndex x d) where
  toFun y := (s y).weight.dist
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Law.dist, Measure.sum_apply _ hA, smul_apply, smul_eq_mul, tsum_fintype]
    exact Finset.measurable_fun_sum _ fun z _ =>
      ((measurable_pi_apply z).comp h.measurable_weight).ennreal_ofReal.mul measurable_const

instance weights_markov : IsMarkovKernel (weights x k d s h) where
  isProbabilityMeasure y := inferInstanceAs (IsProbabilityMeasure (s y).weight.dist)

theorem weights_eq (y : Space d.dimK) : weights x k d s h y = (s y).weight.dist := rfl

def postKernel (h : Record x k d s v i j) : Kernel (Tag x d) (Fin d.count) where
  toFun z := ((s z.1).post z.2).dist
  measurable' := by
    refine measurable_from_prod_countable_left fun a => ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Law.dist, Measure.sum_apply _ hA, smul_apply, smul_eq_mul, tsum_fintype]
    exact Finset.measurable_fun_sum _ fun z _ =>
      ((measurable_pi_apply z).comp ((measurable_pi_apply a).comp h.measurable_post)).ennreal_ofReal.mul
        measurable_const

instance postKernel_markov : IsMarkovKernel (postKernel x k d s h) where
  isProbabilityMeasure a := inferInstanceAs (IsProbabilityMeasure ((s a.1).post a.2).dist)

theorem postKernel_eq (a : Tag x d) : postKernel x k d s h a = ((s a.1).post a.2).dist := rfl

def labelKernel (h : Record x k d s v i j) := weights x k d s h ⊗ₖ postKernel x k d s h

instance labelKernel_markov : IsMarkovKernel (labelKernel x k d s h) := by
  unfold labelKernel
  infer_instance

abbrev Trial := (Space d.dimK × (LabelIndex x d × Fin d.count)) × Space d.dimK

def trials (T : ℝ) : Measure (Trial x d) :=
  ((law x k d) ⊗ₘ labelKernel x k d s h).prod (normal d.dimK T)

instance trials_prob (T : ℝ) : IsProbabilityMeasure (trials x k d s h T) := by
  unfold trials
  infer_instance

def terminal (t : Trial x d) := √k.θ • t.1.1 + t.2

def retained (t : Trial x d) : Tag x d × Fin d.count := ((t.1.1,t.1.2.1),t.1.2.2)

theorem terminal_meas : Measurable (terminal x k d) :=
  (measurable_fst.fst.const_smul (√k.θ)).add measurable_snd

theorem retained_meas : Measurable (retained x d) :=
  (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd

def terminalLaw (T : ℝ) := (trials x k d s h T).map (terminal x k d)

instance terminalLaw_prob (T : ℝ) : IsProbabilityMeasure (terminalLaw x k d s h T) :=
  (Measure.isProbabilityMeasure_map_iff (terminal_meas x k d).aemeasurable).mpr inferInstance

def terminalPrior (T : ℝ) : Kernel (Space d.dimK) (Tag x d × Fin d.count) :=
  letI : Nonempty (Fin d.count) := nonempty_of_law (prior x k d 0)
  condDistrib (retained x d) (terminal x k d) (trials x k d s h T)

instance terminalPrior_markov (T : ℝ) : IsMarkovKernel (terminalPrior x k d s h T) := by
  unfold terminalPrior
  infer_instance

theorem terminal_prior_joint (T : ℝ) :
    (terminalLaw x k d s h T) ⊗ₘ terminalPrior x k d s h T =
      (trials x k d s h T).map (fun z => (terminal x k d z, retained x d z)) := by
  let : Nonempty (Fin d.count) := nonempty_of_law (prior x k d 0)
  exact compProd_map_condDistrib (terminal_meas x k d).aemeasurable
    (retained_meas x d).aemeasurable

variable (T : ℝ) (b : Heats)

abbrev heatedTrial (t : ℝ) :=
  FineBlock.heated d.symbol (terminalPrior x k d s h T) (tagMean_meas x k d s h) t

def averagedLoss (t : ℝ) :=
  ∫⁻ y, FineBlock.divergence d.basis (fun l => d.Q l+t)
    (heatedTrial x k d s h T t y) ∂terminalLaw x k d s h T

def trialInfo (t : ℝ) :=
  ∫ y, FineBlock.observed (heatedTrial x k d s h T t y) (tagMean x k d s)
    ∂terminalLaw x k d s h T

def trialMean :=
  ∫ y, FineBlock.meanRead d.basis (fun _ => 1+3*b.ξ)
    (heatedTrial x k d s h T (1+b.ξ) y) (tagMean x k d s) ∂terminalLaw x k d s h T

include h in
theorem variance_nonneg (l : Fin d.dimV) : 0 ≤ d.Q l := by
  rcases h.coord l with he|he <;> rw [he]
  exact h.private_nonnegative

include h in
theorem variance_upper (l : Fin d.dimV) : d.Q l ≤ v.g*v.r := by
  rcases h.coord l with he|he <;> rw [he]
  exact h.private_nonnegative

/-- After conditioning on the terminal reading, a fresh heat increment
compares the information of the mean to the actual noisy block. -/
theorem conditional_means (hx : v.g*v.r ≤ b.ξ)
    (hd : averagedLoss x k d s h T (1+b.ξ) ≠ ∞) :
    ∃ U, trialMean x k d s h T b ≤ U ∧
      FineInformation.Continuation (trialInfo x k d s h T (1+b.ξ)) U b.ξ
        ((v.g*v.r+(1+b.ξ))*(averagedLoss x k d s h T (1+b.ξ)).toReal) := by
  let ν := terminalLaw x k d s h T
  let B := fun l => d.Q l+(1+b.ξ)
  let Y := heatedTrial x k d s h T (1+b.ξ)
  have ht := b.ξ_pos
  have hp := h.private_nonnegative
  have hv (l : Fin d.dimV) : 0 < B l :=
    add_pos_of_nonneg_of_pos (variance_nonneg x k d s h l) (by positivity)
  have hu (l : Fin d.dimV) : B l ≤ v.g*v.r+(1+b.ξ) :=
    add_le_add_left (variance_upper x k d s h l) _
  have hw (l : Fin d.dimV) : B l + b.ξ ≤ 1+3*b.ξ := by
    linarith only [hu l,hx]
  have hf := FineBlock.source_finite d.symbol (terminalPrior x k d s h T)
    (tagMean_meas x k d s h) (show 0 < 1+b.ξ by positivity) ν
  have hc := FineBlock.forward_conditional ν d.basis B Y
    (tagMean_meas x k d s h) hv hu (by positivity) hd hf ht hw
  have he := integral_toReal (μ := ν)
    (FineBlock.measurable_divergence d.basis B Y).aemeasurable
    (ae_lt_top (FineBlock.measurable_divergence d.basis B Y) hd)
  rw [he] at hc
  exact hc

theorem averagedLoss_anti {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    averagedLoss x k d s h T t ≤ averagedLoss x k d s h T u :=
  lintegral_mono (FineBlock.divergence_anti d.basis d.Q d.symbol (terminalPrior x k d s h T)
    (tagMean_meas x k d s h) hu hut (variance_nonneg x k d s h))

/-- Keep the label and the late reading, leaving the true symbol
distributed by the same label-specific posterior. -/
private theorem terminal_pair :
    (trials x k d s h T).map (fun z =>
      ((terminal x k d z,(retained x d z).1),(retained x d z).2)) =
    (((law x k d ⊗ₘ weights x k d s h).prod (normal d.dimK T)).map
      (fun z => (√k.θ • z.1.1 + z.2,z.1))) ⊗ₘ
        Kernel.prodMkLeft (Space d.dimK) (postKernel x k d s h) := by
  let f (z : Tag x d × Space d.dimK) := (√k.θ • z.1.1 + z.2,z.1)
  have hf : Measurable f :=
    ((measurable_fst.fst.const_smul (√k.θ)).add measurable_snd).prodMk measurable_fst
  have he := NoisyDisclosure.reference (law x k d ⊗ₘ weights x k d s h) (normal d.dimK T)
    (postKernel x k d s h) (Kernel.prodMkLeft (Space d.dimK) (postKernel x k d s h))
    hf (fun _ _ => rfl)
  have hg := ((terminal_meas x k d).prodMk (retained_meas x d).fst).prodMk (retained_meas x d).snd
  unfold trials labelKernel
  rw [← Measure.compProd_assoc', NoisyDisclosure.append_map _ _ MeasurableEquiv.prodAssoc.measurable
    hg]
  exact he

private theorem terminal_tags :
    (terminalLaw x k d s h T ⊗ₘ (terminalPrior x k d s h T).map Prod.fst) =
      ((law x k d ⊗ₘ weights x k d s h).prod (normal d.dimK T)).map
        (fun z => (√k.θ • z.1.1 + z.2,z.1)) := by
  have he := congrArg Measure.fst (terminal_pair x k d s h T)
  rw [Measure.fst_map_prodMk ((terminal_meas x k d).prodMk (retained_meas x d).fst)
    (retained_meas x d).snd, Measure.fst_compProd] at he
  rw [Measure.compProd_map measurable_fst, terminal_prior_joint, Measure.map_map
    (measurable_id.prodMap measurable_fst) ((terminal_meas x k d).prodMk (retained_meas x d))]
  exact he

theorem terminal_tag_law :
    ((terminalPrior x k d s h T).map Prod.fst) ∘ₘ terminalLaw x k d s h T =
      (law x k d) ⊗ₘ weights x k d s h := by
  have hm : Measurable (fun z : Tag x d × Space d.dimK => √k.θ • z.1.1 + z.2) :=
    (measurable_fst.fst.const_smul (√k.θ)).add measurable_snd
  rw [← Measure.snd_compProd, terminal_tags, Measure.snd_map_prodMk hm measurable_fst,
    ← Measure.fst, Measure.fst_prod]

theorem terminal_factor :
    ∀ᵐ y ∂terminalLaw x k d s h T, terminalPrior x k d s h T y =
      (terminalPrior x k d s h T y).fst ⊗ₘ postKernel x k d s h := by
  let κ := (terminalPrior x k d s h T).map Prod.fst
  let η := Kernel.prodMkLeft (Space d.dimK) (postKernel x k d s h)
  let : Nonempty (Fin d.count) := nonempty_of_law (prior x k d 0)
  have he : terminalPrior x k d s h T =ᵐ[terminalLaw x k d s h T] κ ⊗ₖ η := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (terminal_meas x k d)
      (retained_meas x d) ?_
    change _ = (terminalLaw x k d s h T) ⊗ₘ (κ ⊗ₖ η)
    unfold κ η
    rw [← Measure.compProd_assoc',terminal_tags,← terminal_pair,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable
        (((terminal_meas x k d).prodMk (retained_meas x d).fst).prodMk (retained_meas x d).snd)]
    rfl
  filter_upwards [he] with y hy
  refine hy.trans ?_
  ext A hA
  rw [Kernel.compProd_apply hA, Measure.compProd_apply hA]
  unfold κ
  rw [Kernel.map_apply _ measurable_fst]
  rfl


end Six.PilotCharge
