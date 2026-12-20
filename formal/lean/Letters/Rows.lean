import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The real rate region

All rows here have already been averaged by channel-use shares. The rate split is
common to all states. A row and a split component use doubled units, whereas
`Rates.pair`, `Rates.sum` and the arguments of `Rows.Compact` use ordinary units.
-/

namespace Letters

structure Rows where
  a₁ : ℝ
  b₁ : ℝ
  c₁ : ℝ
  d₁ : ℝ
  a₂ : ℝ
  b₂ : ℝ
  c₂ : ℝ
  d₂ : ℝ

structure Rates where
  s₁ : ℝ
  t₁ : ℝ
  s₂ : ℝ
  t₂ : ℝ

noncomputable def Rates.sum (r : Rates) : ℝ := (r.s₁ + r.t₁ + r.s₂ + r.t₂) / 2

noncomputable def Rates.pair (r : Rates) : ℝ × ℝ := ((r.s₁ + r.t₁) / 2, (r.s₂ + r.t₂) / 2)

theorem Rates.pair_sum (r : Rates) : r.pair.1 + r.pair.2 = r.sum := by
  unfold pair sum
  dsimp
  rw [← add_div, add_assoc (r.s₁ + r.t₁)]

structure Rates.Nonneg (r : Rates) : Prop where
  s₁ : 0 ≤ r.s₁
  t₁ : 0 ≤ r.t₁
  s₂ : 0 ≤ r.s₂
  t₂ : 0 ≤ r.t₂

namespace Rows

def S (x : Rows) : ℝ := x.d₁ + x.a₂
def T (x : Rows) : ℝ := x.d₂ + x.a₁
def D (x : Rows) : ℝ := x.c₁ + x.c₂

structure Allows (x : Rows) (r : Rates) : Prop where
  nonneg : r.Nonneg
  a₁ : r.s₁ ≤ x.a₁
  b₁ : r.s₁ + r.t₁ ≤ x.b₁
  c₁ : r.s₁ + r.t₂ ≤ x.c₁
  d₁ : r.s₁ + r.t₁ + r.t₂ ≤ x.d₁
  a₂ : r.s₂ ≤ x.a₂
  b₂ : r.s₂ + r.t₂ ≤ x.b₂
  c₂ : r.s₂ + r.t₁ ≤ x.c₂
  d₂ : r.s₂ + r.t₂ + r.t₁ ≤ x.d₂

variable {x : Rows} {r : Rates}

theorem Allows.sum_le_S (h : x.Allows r) : 2 * r.sum ≤ x.S := by
  unfold Rates.sum S
  linarith only [h.d₁, h.a₂]

theorem Allows.sum_le_T (h : x.Allows r) : 2 * r.sum ≤ x.T := by
  unfold Rates.sum T
  linarith only [h.d₂, h.a₁]

theorem Allows.sum_le_D (h : x.Allows r) : 2 * r.sum ≤ x.D := by
  unfold Rates.sum D
  linarith only [h.c₁, h.c₂]

/-- Compact HK inequalities on an ordinary rate pair. -/
structure Compact (x : Rows) (p : ℝ × ℝ) : Prop where
  first_nonneg : 0 ≤ p.1
  second_nonneg : 0 ≤ p.2
  first_b : 2 * p.1 ≤ x.b₁
  second_b : 2 * p.2 ≤ x.b₂
  first_ac : 2 * p.1 ≤ x.a₁ + x.c₂
  second_ac : 2 * p.2 ≤ x.a₂ + x.c₁
  sum_le_S : 2 * (p.1 + p.2) ≤ x.S
  sum_le_T : 2 * (p.1 + p.2) ≤ x.T
  sum_le_D : 2 * (p.1 + p.2) ≤ x.D
  weighted_first : 2 * (2 * p.1 + p.2) ≤ x.d₁ + x.a₁ + x.c₂
  weighted_second : 2 * (p.1 + 2 * p.2) ≤ x.d₂ + x.a₂ + x.c₁

theorem Allows.compact (h : x.Allows r) : x.Compact r.pair := by
  constructor
  · simp only [Rates.pair]; linarith only [h.nonneg.s₁, h.nonneg.t₁]
  · simp only [Rates.pair]; linarith only [h.nonneg.s₂, h.nonneg.t₂]
  · simp only [Rates.pair]; linarith only [h.b₁]
  · simp only [Rates.pair]; linarith only [h.b₂]
  · simp only [Rates.pair]; linarith only [h.a₁, h.c₂, h.nonneg.s₂]
  · simp only [Rates.pair]; linarith only [h.a₂, h.c₁, h.nonneg.s₁]
  · rw [Rates.pair_sum]; exact h.sum_le_S
  · rw [Rates.pair_sum]; exact h.sum_le_T
  · rw [Rates.pair_sum]; exact h.sum_le_D
  · simp only [Rates.pair]; linarith only [h.d₁, h.a₁, h.c₂]
  · simp only [Rates.pair]; linarith only [h.d₂, h.a₂, h.c₁]

/-- Structural inequalities required of the averaged information rows.
The two final bounds on the private plus own-common increments require a
separate independence argument when instantiating the rows with a law. -/
structure Valid (x : Rows) : Prop where
  a₁_nonneg : 0 ≤ x.a₁
  a₂_nonneg : 0 ≤ x.a₂
  a₁_le_c₁ : x.a₁ ≤ x.c₁
  a₂_le_c₂ : x.a₂ ≤ x.c₂
  c₁_le_d₁ : x.c₁ ≤ x.d₁
  c₂_le_d₂ : x.c₂ ≤ x.d₂
  b₁_bound : x.a₁ + x.d₁ - x.c₁ ≤ x.b₁
  b₂_bound : x.a₂ + x.d₂ - x.c₂ ≤ x.b₂

def corner (x : Rows) : Rates := ⟨x.a₁, x.d₁ - x.c₁, x.a₂, x.d₂ - x.c₂⟩

theorem corner_matches (hST : x.S = x.T) (hTD : x.T = x.D) :
    x.corner.t₁ = x.c₂ - x.a₂ ∧ x.corner.t₂ = x.c₁ - x.a₁ := by
  unfold S T D at *
  simp only [corner]
  constructor <;> linarith

theorem corner_allows (hv : x.Valid) (hST : x.S = x.T) (hTD : x.T = x.D) :
    x.Allows x.corner := by
  obtain ⟨ht₁, ht₂⟩ := corner_matches hST hTD
  refine ⟨⟨hv.a₁_nonneg, sub_nonneg.mpr hv.c₁_le_d₁,
    hv.a₂_nonneg, sub_nonneg.mpr hv.c₂_le_d₂⟩, le_rfl, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · simpa only [corner, ← add_sub_assoc] using hv.b₁_bound
  · rw [ht₂]; simp [corner]
  · rw [ht₂]; simp only [corner]; linarith
  · simpa only [corner, ← add_sub_assoc] using hv.b₂_bound
  · rw [ht₁]; simp [corner]
  · rw [ht₁]; simp only [corner]; linarith

theorem corner_sum (hST : x.S = x.T) (hTD : x.T = x.D) :
    x.corner.sum = (x.S + x.T) / 4 := by
  unfold Rates.sum corner
  simp only
  unfold S T D at *
  linarith

theorem common_corner (hv : x.Valid) (hST : x.S = x.T) (hTD : x.T = x.D) :
    ∃ r, x.Allows r ∧ r.sum = (x.S + x.T) / 4 :=
  ⟨x.corner, corner_allows hv hST hTD, corner_sum hST hTD⟩

end Rows

/-- The nonempty subsets of one receiver's three decoded messages.
Here `u` is the private seed, `w` its own common auxiliary, and `v` the
other common auxiliary. Each rank conditions on the complementary inputs. -/
structure MAC where
  u : ℝ
  w : ℝ
  v : ℝ
  uw : ℝ
  uv : ℝ
  wv : ℝ
  uwv : ℝ

namespace MAC

/-- Only the four submodularity instances needed for the order w, v, u.
The empty set has rank zero. -/
structure ChainBounds (m : MAC) : Prop where
  w_uv : m.uwv ≤ m.w + m.uv
  v_u : m.uv ≤ m.v + m.u
  uw_uv : m.uwv + m.u ≤ m.uw + m.uv
  wv_u : m.uwv ≤ m.wv + m.u

structure Allows (m : MAC) (s t other : ℝ) : Prop where
  u : s ≤ m.u
  w : t ≤ m.w
  v : other ≤ m.v
  uw : s + t ≤ m.uw
  uv : s + other ≤ m.uv
  wv : t + other ≤ m.wv
  uwv : s + t + other ≤ m.uwv

theorem chain_corner {m : MAC} (h : m.ChainBounds) :
    m.Allows m.u (m.uwv - m.uv) (m.uv - m.u) := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h.w_uv]
  · linarith only [h.v_u]
  · linarith only [h.uw_uv]
  · linarith only []
  · linarith only [h.wv_u]
  · linarith only []

end MAC

/-- Rows obtained by identifying the four subsets that contain the seed.
For a deterministic input map this identification and the chain bounds
must be supplied by the information-theoretic argument. -/
def MAC.rows (m n : MAC) : Rows :=
  ⟨m.u, m.uw, m.uv, m.uwv, n.u, n.uw, n.uv, n.uwv⟩

theorem MAC.common_corner {m n : MAC} (hm : m.ChainBounds) (hn : n.ChainBounds)
    (hu : 0 ≤ m.u) (hu' : 0 ≤ n.u) (hv : m.u ≤ m.uv) (hv' : n.u ≤ n.uv)
    (hw : m.uv ≤ m.uwv) (hw' : n.uv ≤ n.uwv)
    (hST : (m.rows n).S = (m.rows n).T) (hTD : (m.rows n).T = (m.rows n).D) :
    ∃ r : Rates, (m.rows n).Allows r ∧ r.sum = ((m.rows n).S + (m.rows n).T) / 4 ∧
      m.Allows r.s₁ r.t₁ r.t₂ ∧ n.Allows r.s₂ r.t₂ r.t₁ := by
  have valid : (m.rows n).Valid := by
    refine ⟨hu, hu', hv, hv', hw, hw', ?_, ?_⟩
    · simp only [rows]; linarith only [hm.uw_uv]
    · simp only [rows]; linarith only [hn.uw_uv]
  obtain ⟨ht₁, ht₂⟩ := Rows.corner_matches hST hTD
  refine ⟨_, Rows.corner_allows valid hST hTD, Rows.corner_sum hST hTD, ?_, ?_⟩
  · rw [ht₂]; exact MAC.chain_corner hm
  · rw [ht₁]; exact MAC.chain_corner hn

/-- For stochastic encoders, even one-sided comparisons of the three ranks at
each receiver suffice for the sum converse. No comparison for `uw` is used. -/
theorem MAC.sum_bounds {m n : MAC} {x : Rows} {r : Rates}
    (hm : m.Allows r.s₁ r.t₁ r.t₂) (hn : n.Allows r.s₂ r.t₂ r.t₁)
    (ha₁ : m.u ≤ x.a₁) (hc₁ : m.uv ≤ x.c₁) (hd₁ : m.uwv ≤ x.d₁)
    (ha₂ : n.u ≤ x.a₂) (hc₂ : n.uv ≤ x.c₂) (hd₂ : n.uwv ≤ x.d₂) :
    2 * r.sum ≤ x.S ∧ 2 * r.sum ≤ x.T ∧ 2 * r.sum ≤ x.D := by
  unfold Rates.sum Rows.S Rows.T Rows.D
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hm.uwv.trans hd₁, hn.u.trans ha₂]
  · linarith only [hn.uwv.trans hd₂, hm.u.trans ha₁]
  · linarith only [hm.uv.trans hc₁, hn.uv.trans hc₂]

end Letters
