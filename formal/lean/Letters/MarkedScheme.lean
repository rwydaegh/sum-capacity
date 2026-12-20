import Letters.ChannelInfo
import Letters.PublicLists
import Letters.JointSenders
import Letters.CombineChannel

/-! The public variable is the Gaussian list itself. At each list the
senders use their independent private probability spaces. -/

noncomputable section

namespace Letters.MarkedScheme

open MeasureTheory ProbabilityTheory Real IndexRate JointList Averaging Smoothed

abbrev Source₁ (ι : Type) (n : ℕ) := (ι → Space n) × Seed ι (Space n) × ι
abbrev Source₂ (ι : Type) (n : ℕ) := (ι → Space n) × ι × Seed ι (Space n)

def lists (ι : Type) [Fintype ι] (n : ℕ) := Measure.pi (fun _ : ι => stdGaussian (Space n))

def source₁ (ι : Type) [Fintype ι] [MeasurableSpace ι] (n : ℕ) : Measure (Source₁ ι n) :=
  (lists ι n).prod ((seeds ι (Space n)).prod (Fano.uniform ι))

def source₂ (ι : Type) [Fintype ι] [MeasurableSpace ι] (n : ℕ) : Measure (Source₂ ι n) :=
  (lists ι n).prod ((Fano.uniform ι).prod (seeds ι (Space n)))

variable {ι : Type} {n : ℕ}

def mix₁ (p v σ g q : ℝ) (z : Source₁ ι n) :=
  signal p v z.2.1 + (σ * √g) • ((σ * √q) • z.1 z.2.2)

def mix₂ (p v σ τ g q : ℝ) (z : Source₂ ι n) :=
  (σ * √q) • z.1 z.2.1 + (τ * √g) • signal p v z.2.2

def side₁ (e : Space n) (x b p v : ℝ) (z : Source₁ ι n) :=
  (z.1, label e x b p v z.1 z.2.1)

def side₂ (e : Space n) (x b p v : ℝ) (z : Source₂ ι n) :=
  (z.1, label e x b p v z.1 z.2.2)

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
    {p v σ τ g q : ℝ}

instance lists_prob : IsProbabilityMeasure (lists ι n) := by
  unfold lists
  infer_instance

instance source₁_prob : IsProbabilityMeasure (source₁ ι n) := by
  unfold source₁
  infer_instance

instance source₂_prob : IsProbabilityMeasure (source₂ ι n) := by
  unfold source₂
  infer_instance

omit [MeasurableSingletonClass ι] in
theorem measurable_side₁ (e : Space n) (x b p v : ℝ) :
    Measurable (side₁ (ι := ι) e x b p v) :=
  measurable_fst.prodMk ((measurable_label e x b p v).comp
    (measurable_fst.prodMk measurable_snd.fst))

omit [MeasurableSingletonClass ι] in
theorem measurable_side₂ (e : Space n) (x b p v : ℝ) :
    Measurable (side₂ (ι := ι) e x b p v) :=
  measurable_fst.prodMk ((measurable_label e x b p v).comp
    (measurable_fst.prodMk measurable_snd.snd))

omit [Nonempty ι] in
private theorem selected : Measurable (fun z : (ι → Space n) × ι => z.1 z.2) :=
  measurable_from_prod_countable_left fun i => measurable_pi_apply i

omit [Nonempty ι] in
theorem measurable_mix₁ (p v σ g q : ℝ) :
    Measurable (mix₁ (ι := ι) (n := n) p v σ g q) :=
  ((measurable_signal p v).comp measurable_snd.fst).add
    (((selected.comp (measurable_fst.prodMk measurable_snd.snd)).const_smul (σ * √q)).const_smul (σ * √g))

omit [Nonempty ι] in
theorem measurable_mix₂ (p v σ τ g q : ℝ) :
    Measurable (mix₂ (ι := ι) (n := n) p v σ τ g q) :=
  ((selected.comp (measurable_fst.prodMk measurable_snd.fst)).const_smul (σ * √q)).add
    (((measurable_signal p v).comp measurable_snd.snd).const_smul (τ * √g))

private theorem selected_mem (hn : 0 < n) (hq : 0 < q) (hσ : σ^2 = 1) :
    MemLp (fun z : (ι → Space n) × ι => (σ * √q) • z.1 z.2) 2
      ((lists ι n).prod (Fano.uniform ι)) :=
  (memLp_two_iff_integrable_sq_norm
    (selected.const_smul (σ * √q)).aestronglyMeasurable).mpr (sender₂_energy hn hq hσ).1

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
private theorem seed_mem (p v : ℝ) :
    MemLp (signal p v) 2 (seeds ι (Space n)) :=
  (memLp_two_iff_integrable_sq_norm (measurable_signal p v).aestronglyMeasurable).mpr
    (signal_energy p v)

theorem energy_mix₁ (hn : 0 < n) (hq : 0 < q) (hσ : σ^2 = 1) (p v g : ℝ) :
    Integrable (fun z => ‖mix₁ p v σ g q z‖ ^ 2) (source₁ ι n) := by
  have ha : MeasurePreserving (fun z : Source₁ ι n => z.2.1)
      (source₁ ι n) (seeds ι (Space n)) := measurePreserving_fst.comp measurePreserving_snd
  have hb : MeasurePreserving (fun z : Source₁ ι n => (z.1,z.2.2))
      (source₁ ι n) ((lists ι n).prod (Fano.uniform ι)) :=
    (MeasurePreserving.id _).prod measurePreserving_snd
  exact (memLp_two_iff_integrable_sq_norm (measurable_mix₁ p v σ g q).aestronglyMeasurable).mp
    (((seed_mem p v).comp_measurePreserving ha).add
      (((selected_mem hn hq hσ).comp_measurePreserving hb).const_smul (σ * √g)))

theorem energy_mix₂ (hn : 0 < n) (hq : 0 < q) (hσ : σ^2 = 1) (p v τ g : ℝ) :
    Integrable (fun z => ‖mix₂ p v σ τ g q z‖ ^ 2) (source₂ ι n) := by
  have ha : MeasurePreserving (fun z : Source₂ ι n => z.2.2)
      (source₂ ι n) (seeds ι (Space n)) := measurePreserving_snd.comp measurePreserving_snd
  have hb : MeasurePreserving (fun z : Source₂ ι n => (z.1,z.2.1))
      (source₂ ι n) ((lists ι n).prod (Fano.uniform ι)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  exact (memLp_two_iff_integrable_sq_norm (measurable_mix₂ p v σ τ g q).aestronglyMeasurable).mp
    (((selected_mem hn hq hσ).comp_measurePreserving hb).add
      (((seed_mem p v).comp_measurePreserving ha).const_smul (τ * √g)))

section Means

variable {V Ω W U : Type} [MeasurableSpace V] [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace U] {ν : Measure V} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

private def Mean (ν : Measure V) (f : V → ℝ) (r : ℝ) : Prop :=
  Integrable f ν ∧ (∫ z, f z ∂ν) = r

private theorem fixed {f : V → ℝ} {a : ℝ} (h : ∀ z, f z = a) : Mean ν f a := by
  rw [funext h]
  exact ⟨integrable_const _, by simp⟩

omit [IsProbabilityMeasure ν] in
private theorem delta {f g : V → ℝ} {a b : ℝ} (c : ℝ) (hf : Mean ν f a) (hg : Mean ν g b) :
    Mean ν (fun z => c * (f z - g z)) (c * (a - b)) := by
  exact ⟨(hf.1.sub' hg.1).const_mul _, by
    rw [integral_const_mul, integral_sub hf.1 hg.1, hf.2, hg.2]⟩

/-- Two equivalent orderings of the retained data give the same conditional entropy. -/
private theorem relabel [StandardBorelSpace W]
    {L : V × Ω → W} {X : V × Ω → Space n} (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) (ν.prod μ)) {f : V × W → U} {r : U → V × W}
    (hf : Measurable f) (hr : Measurable r) (he : Function.LeftInverse r f) :
    Mean ν (fun v => entropyGiven μ (fun ω => L (v, ω)) (fun ω => X (v, ω)))
      (entropyGiven (ν.prod μ) (fun z => f (z.1,L z)) X) := by
  obtain ⟨hint, hav⟩ := PublicLists.entropyGiven hL hX hi
  refine ⟨hint, hav.trans (le_antisymm ?_ ?_)⟩
  · exact Channel.entropyGiven_refinement (measurable_fst.prodMk hL) hX hi hf
  · have h := Channel.entropyGiven_refinement (hf.comp (measurable_fst.prodMk hL)) hX hi hr
    simpa only [Function.comp_def, he _] using h

end Means

/-- Physical parameters at one length. The two signs are independent. -/
structure Parameters (n : ℕ) where
  e : Space n
  x : ℝ
  b : ℝ
  p : ℝ
  v : ℝ
  σ : ℝ
  τ : ℝ
  g : ℝ
  q : ℝ
  hn : 0 < n
  hv : 0 < v
  hp : v < p
  hq : 0 < q
  hg : 0 < g
  hσ : σ^2 = 1
  hτ : τ^2 = 1

def noise (n : ℕ) := entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))

namespace Parameters

variable (d : Parameters n)

def left (V : ι → Space n) := sender₁ d.e d.x d.b d.p d.v V
def right (V : ι → Space n) := sender₂ d.σ d.q V
def gain₁ := d.σ * √d.g
def gain₂ := d.τ * √d.g

variable (ι)

def before₁ := entropyGiven (source₁ ι n) (side₁ d.e d.x d.b d.p d.v)
  (mix₁ d.p d.v d.σ d.g d.q)
def after₁ := entropyGiven (source₁ ι n) (fun z => (side₁ d.e d.x d.b d.p d.v z,z.2.2))
  (mix₁ d.p d.v d.σ d.g d.q)
def before₂ := entropyGiven (source₂ ι n) (side₂ d.e d.x d.b d.p d.v)
  (mix₂ d.p d.v d.σ d.τ d.g d.q)
def after₂ := entropyGiven (source₂ ι n) (fun z => (side₂ d.e d.x d.b d.p d.v z,z.2.1))
  (mix₂ d.p d.v d.σ d.τ d.g d.q)
def full₁ := entropyGiven (source₁ ι n) Prod.fst (mix₁ d.p d.v d.σ d.g d.q)
def full₂ := entropyGiven (source₂ ι n) Prod.fst (mix₂ d.p d.v d.σ d.τ d.g d.q)

private theorem known₁ :
    Mean (lists ι n) (fun V => Channel.output d.gain₁ (d.left V) (d.right V) true true)
      (d.after₁ ι) := by
  have hm := (measurable_side₁ (ι := ι) d.e d.x d.b d.p d.v).snd.prodMk measurable_snd.snd
  have h := relabel (ν := lists ι n) (μ := ((seeds ι (Space n)).prod (Fano.uniform ι))) hm
    (measurable_mix₁ (ι := ι) (n := n) d.p d.v d.σ d.g d.q) (energy_mix₁ d.hn d.hq d.hσ d.p d.v d.g)
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) (fun _ => rfl)
  exact h

private theorem unknown₁ :
    Mean (lists ι n) (fun V => Channel.output d.gain₁ (d.left V) (d.right V) true false)
      (d.before₁ ι) := by
  have h := PublicLists.entropyGiven (ν := lists ι n) (μ := ((seeds ι (Space n)).prod (Fano.uniform ι)))
    (measurable_side₁ (ι := ι) d.e d.x d.b d.p d.v).snd
    (measurable_mix₁ (ι := ι) (n := n) d.p d.v d.σ d.g d.q) (energy_mix₁ d.hn d.hq d.hσ d.p d.v d.g)
  exact h

private theorem unlabelled₁ :
    Mean (lists ι n) (fun V => Channel.output d.gain₁ (d.left V) (d.right V) false false)
      (d.full₁ ι) := by
  have h := relabel (ν := lists ι n) (μ := ((seeds ι (Space n)).prod (Fano.uniform ι))) (measurable_const (a := ()))
    (measurable_mix₁ (ι := ι) (n := n) d.p d.v d.σ d.g d.q) (energy_mix₁ d.hn d.hq d.hσ d.p d.v d.g)
    measurable_fst (measurable_id.prodMk (measurable_const (a := ()))) (fun _ => rfl)
  exact h

private theorem known₂ :
    Mean (lists ι n) (fun V => Channel.output d.gain₂ (d.right V) (d.left V) true true)
      (d.after₂ ι) := by
  have hm := measurable_snd.fst.prodMk (measurable_side₂ (ι := ι) d.e d.x d.b d.p d.v).snd
  have h := relabel (ν := lists ι n) (μ := ((Fano.uniform ι).prod (seeds ι (Space n)))) hm
    (measurable_mix₂ (ι := ι) (n := n) d.p d.v d.σ d.τ d.g d.q) (energy_mix₂ d.hn d.hq d.hσ d.p d.v d.τ d.g)
    ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)) (fun _ => rfl)
  exact h

private theorem unknown₂ :
    Mean (lists ι n) (fun V => Channel.output d.gain₂ (d.right V) (d.left V) false true)
      (d.before₂ ι) := by
  have h := PublicLists.entropyGiven (ν := lists ι n) (μ := ((Fano.uniform ι).prod (seeds ι (Space n))))
    (measurable_side₂ (ι := ι) d.e d.x d.b d.p d.v).snd
    (measurable_mix₂ (ι := ι) (n := n) d.p d.v d.σ d.τ d.g d.q) (energy_mix₂ d.hn d.hq d.hσ d.p d.v d.τ d.g)
  exact h

private theorem unlabelled₂ :
    Mean (lists ι n) (fun V => Channel.output d.gain₂ (d.right V) (d.left V) false false)
      (d.full₂ ι) := by
  have h := relabel (ν := lists ι n) (μ := ((Fano.uniform ι).prod (seeds ι (Space n)))) (measurable_const (a := ()))
    (measurable_mix₂ (ι := ι) (n := n) d.p d.v d.σ d.τ d.g d.q) (energy_mix₂ d.hn d.hq d.hσ d.p d.v d.τ d.g)
    measurable_fst (measurable_id.prodMk (measurable_const (a := ()))) (fun _ => rfl)
  exact h


private theorem residual₁ :
    Mean (lists ι n) (fun V => Channel.residual d.gain₁ (d.left V) (d.right V)) (noise n) :=
  fixed fun V => first_residual (d.left V) d.gain₁ d.σ d.q V

private theorem residual₂ :
    Mean (lists ι n) (fun V => Channel.residual d.gain₂ (d.right V) (d.left V)) (d.after₂ ι) := by
  have he (V : ι → Space n) : Channel.output d.gain₂ (d.right V) (d.left V) true true =
      Channel.residual d.gain₂ (d.right V) (d.left V) :=
    Channel.after_decoding d.gain₂ (d.right V) (d.left V) (A := id)
      measurable_id (d.right V).measurable_X rfl
  rw [← funext he]
  exact d.known₂ ι

private theorem own :
    Mean (lists ι n) (fun V => Channel.row d.gain₁ (d.left V) (d.right V) false true)
      (log (1 + d.p)) :=
  fixed fun V => first_own d.hn d.hv d.hp d.e d.x d.b d.gain₁ d.σ d.q V

private theorem sole :
    Mean (lists ι n) (fun V => Channel.output d.gain₂ (d.right V) (d.left V) true false)
      (noise n + (n:ℝ) / 2 * log (1 + d.g*d.p)) := by
  have he : d.gain₂^2 = d.g := by
    rw [gain₂, mul_pow, d.hτ, sq_sqrt d.hg.le, one_mul]
  have ha : d.gain₂ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at he
    exact d.hg.ne he
  refine fixed fun V => ?_
  have h := second_known d.hv d.hp ha d.e d.x d.b d.σ d.q V
  rw [he] at h
  exact h

private theorem zero :
    Mean (lists ι n) (fun V => Channel.row d.gain₂ (d.right V) (d.left V) true true) 0 :=
  fixed fun V => private_zero d.gain₂ d.σ d.q V (d.left V)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem power₁ : Mean (lists ι n) (fun V => (d.left V).power) d.p :=
  fixed fun V => sender₁_power d.hn d.hv d.hp d.e d.x d.b V

private theorem power₂ : Mean (lists ι n) (fun V => (d.right V).power) d.q :=
  sender₂_power d.hn d.hq d.hσ

/-- Each state uses two actual channel inputs of length n. -/
def scheme : Scheme.{0} where
  Ω := ι → Space n
  μ := lists ι n
  x := fun V => Channel.rows d.gain₁ d.gain₂ (d.left V) (d.right V)
  p := fun V => (d.left V).power
  q := fun V => (d.right V).power
  int_p := (d.power₁ ι).1
  int_q := (d.power₂ ι).1
  int_a₁ := (delta (2 / n) (d.known₁ ι) (d.residual₁ ι)).1
  int_b₁ := (d.own ι).1
  int_c₁ := (delta (2 / n) (d.unknown₁ ι) (d.residual₁ ι)).1
  int_d₁ := (delta (2 / n) (d.unlabelled₁ ι) (d.residual₁ ι)).1
  int_a₂ := (d.zero ι).1
  int_b₂ := (delta (2 / n) (d.unknown₂ ι) (d.residual₂ ι)).1
  int_c₂ := (delta (2 / n) (d.sole ι) (d.residual₂ ι)).1
  int_d₂ := (delta (2 / n) (d.unlabelled₂ ι) (d.residual₂ ι)).1

theorem mem : d.scheme ι ∈ Channel.laws d.gain₁ d.gain₂ n :=
  ae_of_all _ fun V => ⟨n, d.hn, le_rfl, d.left V, d.right V, rfl, rfl, rfl⟩

theorem powers : (∫ V, (d.scheme ι).p V ∂(d.scheme ι).μ) = d.p ∧
    (∫ V, (d.scheme ι).q V ∂(d.scheme ι).μ) = d.q :=
  ⟨(d.power₁ ι).2, (d.power₂ ι).2⟩

theorem feasible : Feasible (d.scheme ι) d.p d.q :=
  ⟨(d.powers ι).1.le, (d.powers ι).2.le⟩

/-- All eight rows are evaluated before the bounds on the list are applied. -/
def averaged : Rows :=
  let c := 2 / (n:ℝ)
  ⟨c * (d.after₁ ι - noise n), log (1+d.p),
    c * (d.before₁ ι - noise n), c * (d.full₁ ι - noise n),
    0, c * (d.before₂ ι - d.after₂ ι),
    c * (noise n + (n:ℝ) / 2 * log (1 + d.g*d.p) - d.after₂ ι),
    c * (d.full₂ ι - d.after₂ ι)⟩

theorem average_eq : average (d.scheme ι) = d.averaged ι := by
  unfold Averaging.average averaged
  congr 1
  · exact (delta (2 / n) (d.known₁ ι) (d.residual₁ ι)).2
  · exact (d.own ι).2
  · exact (delta (2 / n) (d.unknown₁ ι) (d.residual₁ ι)).2
  · exact (delta (2 / n) (d.unlabelled₁ ι) (d.residual₁ ι)).2
  · exact (d.zero ι).2
  · exact (delta (2 / n) (d.unknown₂ ι) (d.residual₂ ι)).2
  · exact (delta (2 / n) (d.sole ι) (d.residual₂ ι)).2
  · exact (delta (2 / n) (d.unlabelled₂ ι) (d.residual₂ ι)).2

theorem residual_gain :
    (∫ V, 2 / (n:ℝ) * (Channel.residual d.gain₂ (d.right V) (d.left V) - noise n)
      ∂lists ι n) = 2 / (n:ℝ) * (d.after₂ ι - noise n) :=
  (delta (2 / n) (d.residual₂ ι) (fixed (f := fun _ => noise n) (fun _ => rfl))).2

/-- Apply the bounds for the index and the two list disclosures. The
subtracted entropy at receiver two occurs in both of its sum constraints. -/
theorem covers {a δ i y z : ℝ}
    (hfirst : (∫ V, Channel.row d.gain₁ (d.left V) (d.right V) true true ∂lists ι n) = a)
    (hresidual : (∫ V, 2 / (n:ℝ) * (Channel.residual d.gain₂ (d.right V) (d.left V) -
      noise n) ∂lists ι n) = a - δ)
    (hrate₁ : i ≤ 2 / (n:ℝ) * (d.before₁ ι - d.after₁ ι))
    (hrate₂ : z - log (1 + d.g*d.p) ≤ 2 / (n:ℝ) * (d.before₂ ι - d.after₂ ι))
    (houtput₁ : 2 / (n:ℝ) * (d.full₁ ι - noise n) = y)
    (houtput₂ : 2 / (n:ℝ) * (d.full₂ ι - noise n) = z) :
    Admission.Covers (average (d.scheme ι))
      ⟨a, log (1+d.p), a + i, y, 0, z - log (1 + d.g*d.p),
        log (1 + d.g*d.p) + (δ-a), z + (δ-a)⟩ := by
  have ha := (delta (2 / n) (d.known₁ ι) (d.residual₁ ι)).2.symm.trans hfirst
  have hr := (d.residual_gain ι).symm.trans hresidual
  have hnorm : 2 / (n:ℝ) * ((n:ℝ) / 2 * log (1 + d.g*d.p)) = log (1 + d.g*d.p) := by
    have hn := d.hn
    field_simp
  rw [d.average_eq ι]
  refine ⟨ha.ge, le_rfl, ?_, houtput₁.ge, le_rfl, hrate₂, ?_, ?_⟩
  · change a + i ≤ 2 / (n:ℝ) * (d.before₁ ι - noise n)
    linear_combination hrate₁ - ha
  · change log (1 + d.g*d.p) + (δ-a) ≤ 2 / (n:ℝ) * (noise n + (n:ℝ) / 2 * log (1 + d.g*d.p) - d.after₂ ι)
    linear_combination hr - hnorm
  · change z + (δ-a) ≤ 2 / (n:ℝ) * (d.full₂ ι - d.after₂ ι)
    linear_combination hr - houtput₂

end Parameters

open Comparison Scaling

variable {k : ℕ}

/-- The list, threshold, common and private powers at the manuscript's
finite power pair. -/
def parameters (hn : 0 < n) (hg : 0 < g) (hv : 0 < w g k n) (hp : w g k n < P k n)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) : Parameters n :=
  ⟨axis n, x k n, Detection.threshold (Separation.β k) (x k n), P k n, w g k n,
    σ, τ, g, Q k n, hn, hv, hp, by unfold Q; positivity, hg, hσ, hτ⟩

/-- Assemble the marked phase from the two fixed-list averages, the two
index bounds and the two public-list entropy identities. -/
theorem realize (hn : 0 < n) (hg : 0 < g) (hv : 0 < w g k n) (hp : w g k n < P k n)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) [Nonempty (Index k n)] :
    let d := parameters hn hg hv hp hσ hτ
    let I := Index k n
    (∫ V, Channel.row d.gain₁ (d.left V) (d.right V) true true ∂lists I n) =
      MarkedRows.privateRate g k n →
    (∫ V, 2 / (n:ℝ) * (Channel.residual d.gain₂ (d.right V) (d.left V) - noise n)
      ∂lists I n) = MarkedRows.privateRate g k n - LongLetter.difference g k n →
    IndexRate.rate g k n ≤ 2 / (n:ℝ) * (d.before₁ I - d.after₁ I) →
    (MarkedRows.row g k n).b₂ ≤ 2 / (n:ℝ) * (d.before₂ I - d.after₂ I) →
    2 / (n:ℝ) * (d.full₁ I - noise n) =
      log (Sharp.B₁ g (P k n) (Q k n)) - MarkedPhase.e₁ g k n →
    2 / (n:ℝ) * (d.full₂ I - noise n) =
      log (Sharp.B₂ g (P k n) (Q k n)) - MarkedPhase.e₂ g k n →
    ∃ s ∈ Channel.laws (σ * √g) (τ * √g) n, Feasible s (P k n) (Q k n) ∧
      Admission.Covers (average s) (MarkedRows.row g k n) := by
  intro d I ha hr hi hj hy hz
  exact ⟨_, d.mem I, d.feasible I, d.covers I ha hr hi hj hy hz⟩

end Letters.MarkedScheme
