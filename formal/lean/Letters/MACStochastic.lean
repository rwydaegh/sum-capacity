import Letters.Admission
import Letters.MACAverage

/-! Converse for the three decoded messages at each receiver. The
private seed and the common label need not determine the transmitted
vector. Revealing that vector as well can only decrease the entropy
left after decoding. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory Smoothed Averaging
open scoped ENNReal

variable {n : ℕ} {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

section Receiver

variable (a : ℝ) (x y : Input n)

def messages (U : x.Ω → A) (z : x.Ω × y.Ω) := ((x.label z.1,U z.1),y.label z.2)

def messageEntropy (U : x.Ω → A) :=
  entropyGiven (x.μ.prod y.μ) (messages x y U) (fun z => x.X z.1 + a • y.X z.2)

/-- The reference law retains the messages outside the decoded subset
through f. The true law retains all three messages. -/
def subsetInformation (U : x.Ω → A) {f : (x.W × A) × y.W → C} (hf : Measurable f) :=
  information ((x.μ.prod y.μ).prod (stdGaussian (Space n)))
    (messages x y U ∘ Prod.fst) (observation a x y) hf

def stochasticRank (U : x.Ω → A) {f : (x.W × A) × y.W → C} (hf : Measurable f) : ℝ :=
  2 / (n:ℝ) * (subsetInformation a x y U hf).toReal

/-- Each rank is conditional information in doubled nats per use. -/
def stochasticMAC (U : x.Ω → A) : MAC :=
  ⟨stochasticRank a x y U (measurable_fst.fst.prodMk measurable_snd),
   stochasticRank a x y U (measurable_fst.snd.prodMk measurable_snd),
   stochasticRank a x y U (measurable_fst.snd.prodMk measurable_fst.fst),
   stochasticRank a x y U measurable_snd,
   stochasticRank a x y U measurable_fst.fst,
   stochasticRank a x y U measurable_fst.snd,
   stochasticRank a x y U (measurable_const (a := ()))⟩

variable {U : x.Ω → A} {f : (x.W × A) × y.W → C}

private theorem mac_signal :
    Measurable (fun z : x.Ω × y.Ω => x.X z.1 + a • y.X z.2) :=
  (x.measurable_X.comp measurable_fst).add ((y.measurable_X.comp measurable_snd).const_smul a)

theorem subsetInformation_eq (hU : Measurable U) (hf : Measurable f) :
    subsetInformation a x y U hf ≠ ∞ ∧ (subsetInformation a x y U hf).toReal =
      entropyGiven (x.μ.prod y.μ) (f ∘ messages x y U)
        (fun z => x.X z.1 + a • y.X z.2) - messageEntropy a x y U := by
  have hd : Measurable (messages x y U) :=
    (x.measurable_label.prodMk hU).prodMap y.measurable_label
  exact information_eq hd (mac_signal a x y) (signal_energy a x y) hf

theorem stochasticRank_eq (hU : Measurable U) (hf : Measurable f) :
    stochasticRank a x y U hf = 2 / (n:ℝ) *
      (entropyGiven (x.μ.prod y.μ) (f ∘ messages x y U)
        (fun z => x.X z.1 + a • y.X z.2) - messageEntropy a x y U) := by
  rw [stochasticRank, (subsetInformation_eq a x y hU hf).2]

/-- At the finer observation the desired signal is known, so only
interference and noise remain. -/
theorem residual_le_messageEntropy (hU : Measurable U) :
    residual a x y ≤ messageEntropy a x y U := by
  let D := fun z : x.Ω => ((x.label z,U z),x.X z)
  have hd : Measurable D := (x.measurable_label.prodMk hU).prodMk x.measurable_X
  have he := after_decoding a x y (A := D) (f := Prod.snd) hd measurable_snd rfl
  have h := entropyGiven_refinement (hd.prodMap y.measurable_label) (mac_signal a x y)
    (signal_energy a x y) (measurable_fst.fst.prodMk measurable_snd)
  exact he.symm.trans_le h

theorem stochasticRank_le (hU : Measurable U) (hf : Measurable f) :
    stochasticRank a x y U hf ≤ subsetRank a x y (f ∘ messages x y U) := by
  rw [stochasticRank_eq a x y hU hf]
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (residual_le_messageEntropy a x y hU))
    (by positivity)

/-- The four subsets containing the private seed have the usual
channel rows as upper bounds even for stochastic encoding. -/
theorem stochasticMAC_le (hU : Measurable U) :
    (stochasticMAC a x y U).u ≤ row a x y true true ∧
    (stochasticMAC a x y U).uw ≤ row a x y false true ∧
    (stochasticMAC a x y U).uv ≤ row a x y true false ∧
    (stochasticMAC a x y U).uwv ≤ row a x y false false :=
  ⟨stochasticRank_le a x y hU (measurable_fst.fst.prodMk measurable_snd),
    stochasticRank_le a x y hU measurable_snd,
    stochasticRank_le a x y hU measurable_fst.fst,
    stochasticRank_le a x y hU (measurable_const (a := ()))⟩

/-- For deterministic encoding the seven information ranks coincide
with the entropy ranks used for the common corner. -/
theorem stochasticMAC_eq {V : x.Ω → unitInterval} (hV : Measurable V)
    {g : x.W × unitInterval → Space n} (hg : Measurable g)
    (he : ∀ z, x.X z = g (x.label z,V z)) :
    stochasticMAC a x y V = mac a x y V := by
  have h : messageEntropy a x y V = residual a x y := mac_bottom a x y hV (f := g) hg he
  simp only [stochasticMAC, stochasticRank_eq a x y hV, h]
  rfl

end Receiver

section Pair

variable (a b : ℝ) (x y : Input n) {U : x.Ω → A} {V : y.Ω → B}

theorem stochastic_covers (hU : Measurable U) (hV : Measurable V) :
    Admission.Covers (rows a b x y) ((stochasticMAC a x y U).rows (stochasticMAC b y x V)) := by
  obtain ⟨ha,hb,hc,hd⟩ := stochasticMAC_le a x y hU
  obtain ⟨he,hf,hg,hh⟩ := stochasticMAC_le b y x hV
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩

theorem stochastic_sum_bounds (hU : Measurable U) (hV : Measurable V) {r : Rates}
    (hl : (stochasticMAC a x y U).Allows r.s₁ r.t₁ r.t₂)
    (hr : (stochasticMAC b y x V).Allows r.s₂ r.t₂ r.t₁) :
    2 * r.sum ≤ (rows a b x y).S ∧ 2 * r.sum ≤ (rows a b x y).T ∧
      2 * r.sum ≤ (rows a b x y).D := by
  have h := stochastic_covers a b x y hU hV
  exact MAC.sum_bounds hl hr h.a₁ h.c₁ h.d₁ h.a₂ h.c₂ h.d₂

end Pair

/-- State powers, ordinary channel rows and both sets of subset
information ranks all refer to the same pair of encoders. -/
def StochasticState (a b : ℝ) (d : ℕ) (p q : ℝ) (R : Rows) (m k : MAC) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ ∃ x y : Input n, ∃ A B : Type,
    ∃ (_ : MeasurableSpace A) (_ : MeasurableSpace B) (U : x.Ω → A) (V : y.Ω → B),
      Measurable U ∧ Measurable V ∧ p = x.power ∧ q = y.power ∧ R = rows a b x y ∧
      m = stochasticMAC a x y U ∧ k = stochasticMAC b y x V

variable {a b p q : ℝ} {d : ℕ} {R : Rows} {m k : MAC} {s : Scheme.{0}}

theorem StochasticState.covers (h : StochasticState a b d p q R m k) :
    Admission.Covers R (m.rows k) := by
  obtain ⟨_,_,_,x,y,_,_,_,_,_,_,hU,hV,_,_,rfl,rfl,rfl⟩ := h
  exact stochastic_covers a b x y hU hV

/-- Length, alphabets and seed spaces may vary with the public state.
The receiver bounds use one split after averaging, with the original
channel-use weights. -/
structure StochasticSchedule (a b : ℝ) (d : ℕ) (s : Scheme.{0}) where
  left : s.Ω → MAC
  right : s.Ω → MAC
  actual : ∀ᵐ z ∂s.μ, StochasticState a b d (s.p z) (s.q z) (s.x z) (left z) (right z)
  int_left : MAC.IntegrableRanks s.μ left
  int_right : MAC.IntegrableRanks s.μ right

namespace StochasticSchedule

variable (M : StochasticSchedule a b d s)

theorem mem (M : StochasticSchedule a b d s) : s ∈ laws a b d := by
  simp only [laws, Set.mem_ofPred_eq]
  filter_upwards [M.actual] with z hz
  obtain ⟨n,hn,hd,x,y,_,_,_,_,_,_,_,_,hp,hq,he,_,_⟩ := hz
  exact ⟨n,hn,hd,x,y,he,hp,hq⟩

theorem covers :
    Admission.Covers (average s) ((MAC.mean s.μ M.left).rows (MAC.mean s.μ M.right)) :=
  ⟨integral_mono_ae M.int_left.u s.int_a₁ (M.actual.mono fun _ hz => hz.covers.a₁),
   integral_mono_ae M.int_left.uw s.int_b₁ (M.actual.mono fun _ hz => hz.covers.b₁),
   integral_mono_ae M.int_left.uv s.int_c₁ (M.actual.mono fun _ hz => hz.covers.c₁),
   integral_mono_ae M.int_left.uwv s.int_d₁ (M.actual.mono fun _ hz => hz.covers.d₁),
   integral_mono_ae M.int_right.u s.int_a₂ (M.actual.mono fun _ hz => hz.covers.a₂),
   integral_mono_ae M.int_right.uw s.int_b₂ (M.actual.mono fun _ hz => hz.covers.b₂),
   integral_mono_ae M.int_right.uv s.int_c₂ (M.actual.mono fun _ hz => hz.covers.c₂),
   integral_mono_ae M.int_right.uwv s.int_d₂ (M.actual.mono fun _ hz => hz.covers.d₂)⟩

theorem sum_bounds {r : Rates} (hl : (MAC.mean s.μ M.left).Allows r.s₁ r.t₁ r.t₂)
    (hr : (MAC.mean s.μ M.right).Allows r.s₂ r.t₂ r.t₁) :
    2 * r.sum ≤ (average s).S ∧ 2 * r.sum ≤ (average s).T ∧ 2 * r.sum ≤ (average s).D :=
  MAC.sum_bounds hl hr M.covers.a₁ M.covers.c₁ M.covers.d₁
    M.covers.a₂ M.covers.c₂ M.covers.d₂

theorem allows {r : Rates} (hn : r.Nonneg) (hl : (MAC.mean s.μ M.left).Allows r.s₁ r.t₁ r.t₂)
    (hr : (MAC.mean s.μ M.right).Allows r.s₂ r.t₂ r.t₁) : (average s).Allows r :=
  Admission.transfer M.covers ⟨hn,hl.u,hl.uw,hl.uv,hl.uwv,hr.u,hr.uw,hr.uv,hr.uwv⟩

theorem in_region {r : Rates} (hp : Feasible s p q) (hn : r.Nonneg)
    (hl : (MAC.mean s.μ M.left).Allows r.s₁ r.t₁ r.t₂)
    (hr : (MAC.mean s.μ M.right).Allows r.s₂ r.t₂ r.t₁) :
    r.pair ∈ region (laws a b d) p q := by
  exact ⟨s,M.mem,hp,r,M.allows hn hl hr,rfl⟩

end StochasticSchedule

end Letters.Channel
