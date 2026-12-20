import Six.Basic
import Six.Budgets

/-! Gaussian power sharing, with one symmetric phase and two equal-duration
phases interchanged between the users. The sum bounds are doubled. -/
noncomputable section
namespace Six.Gaussian
open Letters GaussianRows

def J (g p q u v : ℝ) :=
  (rows g p q u v).S + (rows g p q u v).T - 2*(rows g p q u v).D

open Averaging Phases Real

variable {a b g P θ A r p q u v : ℝ}

/-- The private and common rates in doubled units. -/
def split (x : Rows) : Rates :=
  ⟨x.a₁, (x.d₁-x.a₁)/2, x.a₁, (x.d₁-x.a₁)/2⟩

theorem split_pair (x : Rows) :
    (split x).pair = (((x.a₁+x.d₁)/2)/2, ((x.a₁+x.d₁)/2)/2) := by
  simp only [split, Rates.pair]
  congr 1 <;> ring

/-- At equality of all three sum bounds the individual bounds follow from
validity. Below that crossing we use the individual common rate comparison. -/
theorem split_allows {x : Rows} (h : x.Valid)
    (ha : x.a₁ = x.a₂) (hb : x.b₁ = x.b₂) (hc : x.c₁ = x.c₂) (hd : x.d₁ = x.d₂)
    (hj : x.S+x.T-2*x.D ≤ 0) (he : x.S+x.T-2*x.D = 0 ∨ x.c₁ ≤ x.b₁) :
    x.Allows (split x) := by
  simp only [Rows.S, Rows.T, Rows.D] at hj he
  have he₁ : x.a₁ + (x.d₁-x.a₁)/2 ≤ x.c₁ := by linarith
  have he₂ : x.a₁ + (x.d₁-x.a₁)/2 ≤ x.b₁ := by
    rcases he with he | he
    · linarith only [he, ha, hc, hd, h.b₁_bound]
    · exact he₁.trans he
  have ht := div_nonneg (sub_nonneg.mpr (h.a₁_le_c₁.trans h.c₁_le_d₁)) (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨⟨h.a₁_nonneg, ht, h.a₁_nonneg, ht⟩, le_rfl, he₂, he₁, ?_, ha.le,
    he₂.trans_eq hb, he₁.trans_eq hc, ?_⟩ <;> simp only [split] <;> linarith

/-- Conditioning on the other common signal, the individual bound at
the intended receiver is at least that at the other receiver. -/
theorem common_bound (hg : 0 ≤ g) (hg1 : g ≤ 1) (hu : 0 ≤ u) (hp : u ≤ p)
    (hv : 0 ≤ v) (q : ℝ) :
    (rows g p q u v).c₂ - (rows g p q u v).a₂ ≤
      (rows g p q u v).b₁ - (rows g p q u v).a₁ := by
  have hp0 := hu.trans hp
  have hh : log ((1+v+g*p)*(1+u+g*v)) ≤ log ((1+p+g*v)*(1+v+g*u)) := by
    apply log_le_log (by positivity)
    have h := mul_nonneg (sub_nonneg.mpr hp)
      (mul_nonneg (sub_nonneg.mpr hg1) (by positivity : 0 ≤ 1+(1+g)*v))
    linarith only [h]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hh
  simp only [rows, f]
  linarith only [hh]

theorem achieve_single (ha : a^2 = g) (hb : b^2 = g) (hg1 : g ≤ 1) (hP : 0 < P)
    (hr : 0 ≤ r) (hrP : r ≤ P) (hj : J g P P r r ≤ 0) :
    Achieves a b P ((rows g P P r r).S/2) := by
  obtain ⟨x, y, he, hx, hy⟩ := Channel.GaussianInputs.realize Nat.one_pos ha hb hr hrP hr hrP
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have hc : (rows g P P r r).c₁ ≤ (rows g P P r r).b₁ := by
    exact (sub_le_sub_iff_right (rows g P P r r).a₁).mp (common_bound hg hg1 hr hrP hr P)
  refine Operational.forward a b hP hP 1 ⟨_, Channel.single_mem a b x y Nat.one_pos le_rfl,
    (Channel.single_feasible ..).mpr ⟨hx.le,hy.le⟩, split (rows g P P r r), ?_, ?_⟩
  · rw [Channel.single_average, he]
    exact split_allows (valid hg hr hr hrP hrP) rfl rfl rfl rfl hj (.inr hc)
  · rw [split_pair]
    simp only [Rows.S, rows, add_comm]

/-- Original units for the six powers. The symmetric state has total
power A and private power r at each sender. -/
def schedule (g θ A r p q u v : ℝ) : Rows :=
  Rows.blend (θ/2) 1 (rows g A A r r) (rows g p q u v) (rows g q p v u)

theorem schedule_symm (g θ A r p q u v : ℝ) :
    let x := schedule g θ A r p q u v
    x.a₁ = x.a₂ ∧ x.b₁ = x.b₂ ∧ x.c₁ = x.c₂ ∧ x.d₁ = x.d₂ := by
  simp only [schedule, Rows.blend, rows, mix]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem schedule_J (g θ A r p q u v : ℝ) :
    let x := schedule g θ A r p q u v
    x.S + x.T - 2*x.D = (1-θ)*J g A A r r + θ*J g p q u v := by
  simp only [schedule, J, Rows.S, Rows.T, Rows.D, Rows.blend, rows, mix]
  ring

theorem schedule_D (g θ A r p q u v : ℝ) :
    (schedule g θ A r p q u v).D =
      (1-θ)*(rows g A A r r).D + θ*(rows g p q u v).D := by
  simp only [schedule, Rows.D, Rows.blend, rows, mix]
  ring

theorem schedule_S (g θ A r p q u v : ℝ) :
    (schedule g θ A r p q u v).S =
      (1-θ)*(rows g A A r r).S + θ/2*((rows g p q u v).S + (rows g p q u v).T) := by
  simp only [schedule, Rows.S, Rows.T, Rows.blend, rows, mix]
  ring

private theorem schedule_common (hg : 0 ≤ g) (hg1 : g ≤ 1) (hs : Channel.Shares (θ/2) 1)
    (hr : 0 ≤ r) (hA : r ≤ A) (hu : 0 ≤ u) (hp : u ≤ p) (hv : 0 ≤ v) (hq : v ≤ q) :
    (schedule g θ A r p q u v).c₁ ≤ (schedule g θ A r p q u v).b₁ := by
  have he := hs.mono (common_bound hg hg1 hr hA hr A)
    (common_bound hg hg1 hu hp hv q) (common_bound hg hg1 hv hq hu p)
  obtain ⟨ha, _, hc, _⟩ := schedule_symm g θ A r p q u v
  rw [hc]
  have hx : ∀ a b c d e f : ℝ,
      mix (θ/2) 1 (a-b) (c-d) (e-f) =
        mix (θ/2) 1 a c e - mix (θ/2) 1 b d f := by
    intros
    unfold mix
    ring
  rw [hx,hx] at he
  change (schedule g θ A r p q u v).c₂ - (schedule g θ A r p q u v).a₂ ≤
    (schedule g θ A r p q u v).b₁ - (schedule g θ A r p q u v).a₁ at he
  rw [ha] at he
  exact (sub_le_sub_iff_right _).mp he

private theorem phase (ha : a^2 = g) (hb : b^2 = g)
    (hu : 0 ≤ u) (hp : u ≤ p) (hv : 0 ≤ v) (hq : v ≤ q) :
    ∃ s ∈ Channel.laws a b 1, Feasible s p q ∧ average s = rows g p q u v := by
  obtain ⟨x, y, he, hx, hy⟩ := Channel.GaussianInputs.realize Nat.one_pos ha hb hu hp hv hq
  exact ⟨_, Channel.single_mem a b x y Nat.one_pos le_rfl,
    (Channel.single_feasible ..).mpr ⟨hx.le,hy.le⟩, (Channel.single_average ..).trans he⟩

theorem shares (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : Channel.Shares (θ/2) 1 :=
  ⟨by linarith, by positivity, by positivity⟩

/-- Realization by three scalar Gaussian laws. Only the averaged powers
are compared with the two codeword budgets. -/
theorem realize (ha : a^2 = g) (hb : b^2 = g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hA : r ≤ A) (hu : 0 ≤ u) (hp : u ≤ p) (hv : 0 ≤ v) (hq : v ≤ q)
    (hpow : (1-θ)*A + θ/2*(p+q) ≤ P) :
    ∃ s ∈ Channel.laws a b 1, Feasible s P P ∧ average s = schedule g θ A r p q u v := by
  obtain ⟨s,hs,hsp,hsr⟩ := phase ha hb hr hA hr hA
  obtain ⟨t,ht,htp,htr⟩ := phase ha hb hu hp hv hq
  obtain ⟨w,hw,hwp,hwr⟩ := phase ha hb hv hq hu hp
  have hh := shares hθ hθ1
  refine ⟨_, hh.mem hs ht hw, ?_, ?_⟩
  · have hf := Budgets.feasible_mix hh hsp htp hwp
    exact ⟨hf.1.trans (by unfold mix; linarith), hf.2.trans (by unfold mix; linarith)⟩
  · rw [hh.average_eq, hsr, htr, hwr]
    rfl

/-- The nonpositive average gap permits half the sum of the averaged
private and full information bounds. At a tie we do not need g ≤ 1. -/
theorem achieve (ha : a^2 = g) (hb : b^2 = g) (hP : 0 < P) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hA : r ≤ A) (hu : 0 ≤ u) (hp : u ≤ p) (hv : 0 ≤ v) (hq : v ≤ q)
    (hpow : (1-θ)*A + θ/2*(p+q) ≤ P)
    (hj : (1-θ)*J g A A r r + θ*J g p q u v ≤ 0)
    (he : (1-θ)*J g A A r r + θ*J g p q u v = 0 ∨ g ≤ 1) :
    Achieves a b P ((schedule g θ A r p q u v).S/2) := by
  obtain ⟨s,hs,hsp,hsr⟩ := realize ha hb hθ hθ1 hr hA hu hp hv hq hpow
  obtain ⟨ha',hb',hc',hd'⟩ := schedule_symm g θ A r p q u v
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have h := shares hθ hθ1
  refine Operational.forward a b hP hP 1 ⟨s, hs, hsp, split (schedule g θ A r p q u v), ?_, ?_⟩
  · rw [hsr]
    have hvld : (schedule g θ A r p q u v).Valid :=
      Rows.blend_valid (valid hg hr hr hA hA) (valid hg hu hv hp hq)
        (valid hg hv hu hq hp) h.rev h.marked h.base
    refine split_allows hvld ha' hb' hc' hd' ((schedule_J ..).trans_le hj) ?_
    exact he.imp ((schedule_J ..).trans ·) (fun hg1 => schedule_common hg hg1 h hr hA hu hp hv hq)
  · rw [split_pair, Rows.S, ha', add_comm]

theorem achieve_tie (ha : a^2 = g) (hb : b^2 = g) (hP : 0 < P) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hA : r ≤ A) (hu : 0 ≤ u) (hp : u ≤ p) (hv : 0 ≤ v) (hq : v ≤ q)
    (hpow : (1-θ)*A + θ/2*(p+q) ≤ P)
    (htie : (1-θ)*J g A A r r + θ*J g p q u v = 0) :
    Achieves a b P (((1-θ)*(rows g A A r r).D + θ*(rows g p q u v).D)/2) := by
  have h := achieve ha hb hP hθ hθ1 hr hA hu hp hv hq hpow htie.le (.inl htie)
  have he := (schedule_J g θ A r p q u v).trans htie
  obtain ⟨ha', _, _, hd'⟩ := schedule_symm g θ A r p q u v
  have hst : (schedule g θ A r p q u v).S = (schedule g θ A r p q u v).T := by
    rw [Rows.S, Rows.T, ha', hd']
  have hsd : (schedule g θ A r p q u v).S = (schedule g θ A r p q u v).D := by
    linarith only [he, hst]
  rwa [hsd, schedule_D] at h

end Six.Gaussian
