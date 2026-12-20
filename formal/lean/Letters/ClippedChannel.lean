import Letters.WeakSignal
import Letters.Clip

/-! From divergence of the two vector outputs to the two scalar tests.
The first output alone bounds both clipping probabilities. -/
noncomputable section

namespace Letters.ClippedChannel
open MeasureTheory ProbabilityTheory InformationTheory Real Comparison
open WeakSignal OutputMoments ScalarMoments
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b g : ℝ} {K n k : ℕ}

def cut (p : ℝ) (z : E) := Clip.truncate (Clip.radius p) ((√p)⁻¹ • z)

omit [FiniteDimensional ℝ E] in
theorem measurable_cut (p : ℝ) : Measurable (cut (E := E) p) :=
  (Clip.measurable_truncate _).comp (measurable_id.const_smul _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cut_bound (p : ℝ) (z : E) : ‖cut p z‖ ≤ 100 * √(log p) := by
  unfold cut Clip.truncate Clip.radius
  split
  · rw [norm_zero]; positivity
  · exact le_of_not_gt (by assumption)

theorem probability {A S : Ω → E}
    (hk : 200 ≤ K) (hn : 12 ≤ n) (hd : Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ g) (hg' : g < 1) (ha : 1/4 ≤ a ^ 2)
    (hA : Measurable A) (hS : Measurable S) (hi : IndepFun A S μ)
    (hs : Integrable S μ) (hc : (∫ ω, S ω ∂μ) = 0)
    (hkl : klDiv (μ.map fun ω => a • A ω + S ω)
      (GaussianList.gaussian E (Clip.variance g K n)) ≤
      ENNReal.ofReal (P K n ^ (-1/2 : ℝ))) :
    μ.real {ω | cut (P K n) (A ω) ≠ (√(P K n))⁻¹ • A ω} ≤ P K n ^ (-0.48 : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < P K n := by unfold P; positivity
  obtain ⟨hv,hgain⟩ := Clip.gain_bound hk hn hg hg' ha
  have hm : Measurable (Clip.normalize (P K n) A) := hA.const_smul _
  have hz : Measurable (Clip.normalize (Clip.variance g K n) S) := hS.const_smul _
  have hind : IndepFun (Clip.normalize (P K n) A) (Clip.normalize (Clip.variance g K n) S) μ :=
    hi.comp (measurable_id.const_smul _) (measurable_id.const_smul _)
  have hc' : (∫ ω, Clip.normalize (Clip.variance g K n) S ω ∂μ) = 0 := by
    unfold Clip.normalize
    rw [integral_smul,hc,smul_zero]
  have he : Clip.normalize (Clip.variance g K n) (fun ω => a • A ω + S ω) =
      fun ω => (a * √(P K n) / √(Clip.variance g K n)) • Clip.normalize (P K n) A ω +
        Clip.normalize (Clip.variance g K n) S ω := by
    funext ω
    unfold Clip.normalize
    rw [smul_add, smul_smul, smul_smul]
    congr 2
    field_simp
  have hj := Clip.normalize_kl (μ := μ) (Y := fun ω => a • A ω + S ω) ((hA.const_smul a).add hS) hv
  rw [he] at hj
  rw [neg_div] at hkl
  have hh := Clip.clip hk hn hd hm hz hind (hs.fun_smul _) hc' hgain (hj.trans hkl)
    (sq_sqrt hn'.le)
  refine le_trans ?_ ((le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans hh)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω h
  change √(n:ℝ) • cut (P K n) (A ω) ≠ √(n:ℝ) • ((√(P K n))⁻¹ • A ω)
  exact fun h' => h (smul_right_injective E (sqrt_pos.2 hn').ne' h')

/-- All variables refer to one public state. The independent remainders
are stated separately to allow arbitrary ambient probability spaces. -/
structure State (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (K : ℕ) (a b : ℝ) where
  n : ℕ
  hn : 12 ≤ n
  law : Measure Ω
  prob : IsProbabilityMeasure law
  A : Ω → E
  B : Ω → E
  W : Ω → E
  Z : Ω → E
  mA : Measurable A
  mB : Measurable B
  mW : Measurable W
  mZ : Measurable Z
  noise₁ : HasLaw W (stdGaussian E) law
  noise₂ : HasLaw Z (stdGaussian E) law
  inputs : IndepFun A B law
  pair₁ : IndepFun (fun ω => (A ω,B ω)) W law
  pair₂ : IndepFun (fun ω => (A ω,B ω)) Z law
  rest₁ : IndepFun A (fun ω => a • B ω + W ω) law
  rest₂ : IndepFun B (fun ω => A ω + W ω) law
  int₁ : Integrable (fun ω => a • B ω + W ω) law
  int₂ : Integrable (fun ω => A ω + W ω) law
  zero₁ : (∫ ω, a • B ω + W ω ∂law) = 0
  zero₂ : (∫ ω, A ω + W ω ∂law) = 0
  kl₁ : klDiv (law.map fun ω => A ω + a • B ω + W ω)
    (GaussianList.gaussian E (1 + P K n + a^2*Q K n)) ≤
    ENNReal.ofReal (P K n ^ (-1/2 : ℝ))
  kl₂ : klDiv (law.map fun ω => B ω + b • A ω + Z ω)
    (GaussianList.gaussian E (1 + Q K n + b^2*P K n)) ≤
    ENNReal.ofReal (P K n ^ (-1/2 : ℝ))

attribute [instance] State.prob

namespace State
variable (d : State E Ω K a b)

theorem changed (hK : 200 ≤ K) (hd : Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ a^2) (hg' : a^2 < 1) :
    d.law.real {ω | cut (P K d.n) (d.A ω) ≠ (√(P K d.n))⁻¹ • d.A ω} ≤
      P K d.n ^ (-0.48 : ℝ) ∧
    d.law.real {ω | cut (P K d.n) (d.B ω) ≠ (√(P K d.n))⁻¹ • d.B ω} ≤
      P K d.n ^ (-0.48 : ℝ) := by
  constructor
  · refine probability hK d.hn hd hg hg' (by norm_num : (1:ℝ)/4 ≤ 1^2) d.mA
      ((d.mB.const_smul _).add d.mW) d.rest₁ d.int₁ d.zero₁ ?_
    simpa only [Pi.add_apply, Pi.smul_apply,one_smul,← add_assoc, Clip.variance] using d.kl₁
  · refine probability hK d.hn hd hg hg' hg d.mB (d.mA.add d.mW)
      d.rest₂ d.int₂ d.zero₂ ?_
    have he : (fun ω => a • d.B ω + (d.A ω + d.W ω)) =
        fun ω => d.A ω + a • d.B ω + d.W ω := by
      funext ω
      rw [← add_assoc,add_comm (a • _)]
    simp only [Pi.add_apply, he]
    exact d.kl₁

theorem one : 1 ≤ (d.n:ℝ) := by
  exact_mod_cast (show 1 ≤ d.n from le_trans (by decide) d.hn)

theorem power : 1 ≤ P K d.n := one_le_pow₀ d.one

def scalar (u : Axis E) (p : ℝ) (z : E) := ⟪u.val, cut p z⟫

omit [FiniteDimensional ℝ E] in
theorem scalar_meas (u : Axis E) (p : ℝ) : Measurable (scalar u p) :=
  (innerSL ℝ u.val).continuous.measurable.comp (measurable_cut p)

omit [FiniteDimensional ℝ E] in
theorem scalar_mom (u : Axis E) (p : ℝ) {A : Ω → E} (h : Measurable A) :
    Through μ (fun ω => scalar u p (A ω)) k := by
  intro j _
  refine (integrable_const ((100 * √(log p)) ^ j)).mono'
    (((scalar_meas u p).comp h).pow_const j).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have he := abs_real_inner_le_norm u.val (cut p (A ω))
  rw [u.property,one_mul] at he
  exact he.trans (cut_bound p _)

variable {T : Type*} (D : T → State E Ω K a b)

def experiment (k : ℕ) : Experiment (T × Axis E) Ω a b k where
  law t := (D t.1).law
  prob _ := inferInstance
  X t ω := scalar t.2 (P K (D t.1).n) ((D t.1).A ω)
  Y t ω := scalar t.2 (P K (D t.1).n) ((D t.1).B ω)
  Z₁ t ω := project t.2.val (P K (D t.1).n) ((D t.1).W ω)
  Z₂ t ω := project t.2.val (P K (D t.1).n) ((D t.1).Z ω)
  xmom t := scalar_mom _ _ (D t.1).mA
  ymom t := scalar_mom _ _ (D t.1).mB
  zmom₁ t := through (project_noise (D t.1).noise₁ t.2.property (D t.1).power) _
  zmom₂ t := through (project_noise (D t.1).noise₂ t.2.property (D t.1).power) _
  inputs t := (D t.1).inputs.comp (scalar_meas _ _) (scalar_meas _ _)
  noise₁ t := (D t.1).pair₁.comp
    (((scalar_meas t.2 _).comp measurable_fst).add
      (((scalar_meas t.2 _).comp measurable_snd).const_mul a)) (project_measurable _ _)
  noise₂ t := (D t.1).pair₂.comp
    (((scalar_meas t.2 _).comp measurable_snd).add
      (((scalar_meas t.2 _).comp measurable_fst).const_mul b)) (project_measurable _ _)

theorem noise (u : Axis E) {W : Ω → E} (h : HasLaw W (stdGaussian E) d.law) :
    HasLaw (fun ω => project u.val (P K d.n) (W ω))
      (gaussianReal 0 (1/(d.n:ℝ)^K).toNNReal) d.law := by
  have he := project_law u.property (zero_lt_one.trans_le d.power) one_pos
  rw [GaussianList.gaussian_one] at he
  exact he.fun_comp h

theorem ratio (hK : 0 < K) : Q K d.n / P K d.n = 1/(d.n:ℝ) := by
  have hn := zero_lt_one.trans_le d.one
  unfold P Q
  rw [show (d.n:ℝ)^K = (d.n:ℝ)^(K-1) * d.n by
    rw [← pow_succ,Nat.sub_add_cancel hK]]
  field_simp


theorem reference_inputs (hK : 0 < K) :
    HasLaw x (gaussianReal 0 (P K d.n / P K d.n).toNNReal) (WeakSignal.law d.n K) ∧
    HasLaw y (gaussianReal 0 (Q K d.n / P K d.n).toNNReal) (WeakSignal.law d.n K) := by
  rw [d.ratio hK,div_self (zero_lt_one.trans_le d.power).ne',toNNReal_one]
  exact ⟨xl _ _,yl _ _⟩

theorem ref_laws (hK : 0 < K) :
    HasLaw (ref₁ a) (gaussianReal 0 ((1 + P K d.n + a^2*Q K d.n) / P K d.n).toNNReal)
      (WeakSignal.law d.n K) ∧
    HasLaw (ref₂ b) (gaussianReal 0 ((1 + Q K d.n + b^2*P K d.n) / P K d.n).toNNReal)
      (WeakSignal.law d.n K) := by
  obtain ⟨hx,hy⟩ := d.reference_inputs hK
  have hp := zero_lt_one.trans_le d.power
  have hq : 0 ≤ Q K d.n := by unfold Q; positivity
  exact ⟨reference_law hp.le hq hp hx hy (zl d.n K) (indep d.n K)
      (indepFun_prod (measurable_fst.add (measurable_snd.const_mul a)) measurable_id),
    reference_law hq hp.le hp hy hx (zl d.n K) (indep d.n K).symm
      (indepFun_prod (measurable_snd.add (measurable_fst.const_mul b)) measurable_id)⟩

def U (t : T × Axis E) (ω : Ω) :=
  project t.2.val (P K (D t.1).n) ((D t.1).A ω + a • (D t.1).B ω + (D t.1).W ω)

def V (t : T × Axis E) (ω : Ω) :=
  project t.2.val (P K (D t.1).n) ((D t.1).B ω + b • (D t.1).A ω + (D t.1).Z ω)

theorem tests (hK : 200 ≤ K) (hd : Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) (hb : b^2 < 1) (t : T × Axis E)
    (hc : P K (D t.1).n ^ (-0.48 : ℝ) + P K (D t.1).n ^ (-0.48 : ℝ) ≤
      P K (D t.1).n ^ (-1 / 4 : ℝ)) :
    Tests (experiment D k) (U D) (V D) K (fun z => (D z.1).n) t := by
  let s := D t.1
  obtain ⟨h₁,h₂⟩ := s.changed hK hd hg ha
  obtain ⟨l₁,l₂⟩ := s.ref_laws (by omega)
  have hp := s.power
  have hq : 0 ≤ Q K s.n := by unfold Q; positivity
  have hq' : Q K s.n ≤ P K s.n := pow_le_pow_right₀ s.one (Nat.sub_le _ _)
  have hA := (measurable_cut (P K s.n)).comp s.mA
  have hB := (measurable_cut (P K s.n)).comp s.mB
  have hsA : ∀ᵐ ω ∂s.law, ‖cut (P K s.n) (s.A ω)‖ ≤ 100 * √(log (P K s.n)) :=
    Filter.Eventually.of_forall fun _ => cut_bound _ _
  have hsB : ∀ᵐ ω ∂s.law, ‖cut (P K s.n) (s.B ω)‖ ≤ 100 * √(log (P K s.n)) :=
    Filter.Eventually.of_forall fun _ => cut_bound _ _
  have hx : Measurable x := measurable_fst.comp measurable_fst
  have hy : Measurable y := measurable_snd.comp measurable_fst
  have h₃ : Measurable (ref₁ a) := (hx.add (hy.const_mul a)).add measurable_snd
  have h₄ : Measurable (ref₂ b) := (hy.add (hx.const_mul b)).add measurable_snd
  have ha' : |a| ≤ 1 := by nlinarith [sq_abs a]
  have hb' : |b| ≤ 1 := by nlinarith [sq_abs b]
  have hp' := zero_lt_one.trans_le hp
  constructor
  · exact projected (μ := s.law) (P := P K s.n) t.2.property ha' hp (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right ha.le hq]) s.mA s.mB hA hB s.mW s.noise₁
      h₃ l₁ hsA hsB hc h₁ h₂ s.kl₁
  · exact projected (μ := s.law) (P := P K s.n) t.2.property hb' hp (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hb.le hp'.le]) s.mB s.mA hB hA s.mZ s.noise₂
      h₄ l₂ hsB hsA hc h₂ h₁ s.kl₂


def atom (s : ℝ) (z : E) := (s * √(d.n:ℝ)) • cut (P K d.n) z

theorem cost {s : ℝ} (hs : |s| = 1) (hK : 200 ≤ K) (hd : Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) :
    let X := Clip.normalize (P K d.n) d.B
    let c := s * √(d.n:ℝ)
    let L := {ω | d.atom s (d.B ω) ≠ c • X ω}
    d.law.real L + (∫ ω in L, ‖c • X ω‖ ^ 2 ∂d.law) ≤ P K d.n ^ (-0.48 : ℝ) := by
  have he : (fun ω => a • d.B ω + (d.A ω + d.W ω)) =
        fun ω => d.A ω + a • d.B ω + d.W ω := by
    funext ω
    rw [← add_assoc,add_comm (a • _)]
  have hh := Clip.raw_clip (S := fun ω => d.A ω + d.W ω) hK d.hn hd hg ha rfl
    (by rw [← sq_abs,hs,one_pow] : s^2=1) d.mB (d.mA.add d.mW) d.rest₂ d.int₂ d.zero₂
    (by rw [he,← neg_div]; exact d.kl₁)
  rw [d.ratio (by omega),one_div,Real.sqrt_inv,div_inv_eq_mul] at hh
  exact hh

open Filter

/-- Each state can use its own finite alphabet for the second input.
No cardinality bound, moment test or density hypothesis on this input is needed. -/
theorem inside_from_outputs {l : Filter T}
    (hK : 262144 ≤ K) (hd : 128*Module.finrank ℝ E ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) (hb : b^2 < 1)
    (hn : Tendsto (fun t => ((D t).n:ℝ)) l atTop)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    {ι : T → Type*} [∀ t, Fintype (ι t)] [∀ t, MeasurableSpace (ι t)]
    [∀ t, MeasurableSingletonClass (ι t)]
    (I : ∀ t, Ω → ι t) (L : ∀ t, ι t → E)
    (mI : ∀ t, Measurable (I t))
    (hB : ∀ t, ∀ᵐ ω ∂(D t).law, (D t).B ω = L t (I t ω)) :
    ∀ᶠ t in l, Estimates (2*((K+7)/8)) (fun i => ((D t).law.map (I t)).real {i})
      (fun i => (D t).atom (σ t) (L t i)) := by
  have hab : |a*b| < 1 := by
    rw [abs_mul]
    have ha' : |a| < 1 := by nlinarith [sq_abs a]
    have hb' : |b| < 1 := by nlinarith [sq_abs b]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb'.le).trans_lt ha'
  have ht := hn.comp (tendsto_comap (f := (Prod.fst : T × Axis E → T)))
  have hp := (tendsto_pow_atTop (by omega : K ≠ 0)).comp ht
  refine inside (experiment D (2*((K+7)/8))) (U := U D) (V := V D) hK rfl hd
    (fun t => (D t).one) hn hab (fun t => (D t.1).noise t.2 (D t.1).noise₁)
    (fun t => (D t.1).noise t.2 (D t.1).noise₂)
    ((hp.eventually changes).mono fun t hc =>
      tests D (by omega) (by omega) hg ha hb t hc) hs
    (fun t i => ((D t).law.map (I t)).real {i}) (fun t i => (D t).atom (σ t) (L t i))
    (fun _ _ => measureReal_nonneg) (fun t => by simp) ?_
  intro t u j _
  let f := fun i => ⟪u.val, (D t).atom (σ t) (L t i)⟫^j
  have hi : Integrable f ((D t).law.map (I t)) := Integrable.of_finite
  have he : (∫ ω, f (I t ω) ∂(D t).law) = ∑ i, ((D t).law.map (I t)).real {i} * f i := by
    rw [← integral_map (mI t).aemeasurable hi.aestronglyMeasurable,integral_fintype hi]
    rfl
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [hB t] with ω ho
  change f (I t ω) = ((σ t * √((D t).n:ℝ)) * scalar u (P K (D t).n) ((D t).B ω))^j
  simp only [f,atom,ho,scalar,real_inner_smul_right]

end State
end Letters.ClippedChannel
