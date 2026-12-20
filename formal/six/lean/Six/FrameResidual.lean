import Six.FrameChosen
import Six.ResidualAverage
import Six.FrameTerminal

/-!
# Residual costs on the two actual rows

The two receivers use the same pair of posterior tables. In particular
the loss in the shared coordinates is measured with the actual sign at
each receiver. All powers below are integrals over those same tables.
-/

noncomputable section
namespace Six.FrameResidual

open Real Filter Letters.Channel Frames FrameCov FrameBridge Comparison Comparison.TwoRows
  FrameClean FrameParameters
open scoped Topology

/-- The two inequalities from the second output still needed after
the bounds on the residual divergences. -/
structure Output (k : Constants) (v : Reference) (f : Frame) (r u : Row) : Prop where
  second : r.Y ≤ secondRef v f r u - r.Dplus - u.Dplus - r.Dstar + r.info + u.bU + r.err
  err : v.a*r.err ≤ 2*v.a*k.θ*f.B + k.fine*√(√v.g)*
    ((r.J+residual v r u+r.R)+(u.J+residual v r u+u.R)+v.g*f.B)

section Table

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j')

def measure (a : ℝ) (hg : 0 < v.g) (i : Row) : Row :=
  { i with Dstar := T.star U a, hDstar := T.star_nonneg U a hg }

theorem complete (f : Frame) (i u : Row)
    (hb : i.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hi : i.D₁ = T.dev 1) (hg : 0 < v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (he : T.sharedDev ≤ t.W*t.δ*v.g*(i.Dstar+u.Dstar))
    (h : Output k v f i u) : T.Pending f i u := by
  obtain ⟨hw,hu⟩ := T.residual_bounds i u hb hg hδ hW hk he
  exact ⟨h.second,hi.trans_le hu,h.err,hw⟩

end Table

section Rows

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats) (m : Smoothing k b)

local notation "f" => common x y k v d
local notation "i₁" => measure T U a₁ hv.hg i
local notation "i₂" => measure U T a₂ hv.hg j
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂

structure Remaining : Prop where
  transport₁ : Transport k v f r₁ r₂
  transport₂ : Transport k v f r₂ r₁
  output₁ : Output k v f r₁ r₂
  output₂ : Output k v f r₂ r₁
  path₁ : ∃ obs, SyncFacts k v f r₁ r₂ b obs ∧ Nonempty (PathWitness k v f r₁ r₂ b m obs)
  path₂ : ∃ obs, SyncFacts k v f r₂ r₁ b obs ∧ Nonempty (PathWitness k v f r₂ r₁ b m obs)

theorem measured (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (he₁ : T.sharedDev ≤ t.W*t.δ*v.g*(T.star U a₁+U.star T a₂))
    (he₂ : U.sharedDev ≤ t.W*t.δ*v.g*(U.star T a₂+T.star U a₁))
    (h : Remaining x y k v d hv a₁ a₂ T U i j b m) :
    Pending x y k v d hv a₁ a₂ T U i₁ i₂ b m :=
  ⟨h.transport₁, h.transport₂,
    complete T f r₁ r₂ rfl rfl hv.hg hδ hW hk he₁ h.output₁,
    complete U f r₂ r₁ rfl rfl hv.hg hδ hW hk he₂ h.output₂, h.path₁,h.path₂⟩

theorem pending (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W)
    (h : Remaining x y k v d hv a₁ a₂ T U i j b m) :
    Pending x y k v d hv a₁ a₂ T U i₁ i₂ b m := by
  have hx : v.g*v.r ≤ 3*v.g := by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le
  exact measured x y k v d hv a₁ a₂ T U i j b m hδ hW hk
    (T.shared_bound U a₁ a₂ 3 ha₁ ha₂ hv.hg hx le_rfl hδ hsmall hpair)
    (U.shared_bound T a₂ a₁ 3 ha₂ ha₁ hv.hg hx le_rfl hδ hsmall hpair) h

end Rows

variable {p : Data} (a : Choice p)

def Needs (δ g : ℝ) : Prop :=
  ∀ (v : Reference), v.g = g → ∀ hv : Valid v δ, v.β ≤ v.α → v.α ≤ 10 →
    ∀ hg : v.g < a.r/6, 64*3*v.g ≤ a.δ*a.r → ∀ a₁ a₂ : ℝ, a₁^2 = v.g → a₂^2 = v.g →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped v.g 8 x y →
    ∀ d : Planes.Decomposition (low x v.g) (low y v.g),
      let w := width a.k v.g
      w ≤ 1 / 32 →
      FrameCov.Bounds x v.g (newLow d w) → FrameCov.Bounds y v.g (low y v.g) →
      (∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
          (e : OrthonormalBasis ι ℝ (Space n)) (f : OrthonormalBasis ι' ℝ (Space n)),
        crossSq x v.g (newLow d w) e + crossSq y v.g (low y v.g) f ≤
          8^2 * w * (u d w : ℝ)) →
      ∀ (T : Table (a.scales hv hg) x d w false) (U : Table (a.scales hv hg) y d w true),
        ∃ i j : Row, Remaining x y a.k v d hv a₁ a₂ T U i j a.b a.m

theorem estimates {δ g : ℝ} (h : Needs a δ g) : FrameParameters.Estimates a δ g := by
  intro v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy T U
  obtain ⟨i,j,hij⟩ := h v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d hw hx hy hxy T U
  exact ⟨_,_,pending x y a.k v d hv a₁ a₂ T U i j a.b a.m ha₁ ha₂
    (a.hδ'.le.trans (by norm_num)) a.unit a.decay hu a.shared hij⟩

end Six.FrameResidual

namespace Six

open Filter Real Set Letters.Operational FrameParameters
open scoped Topology

/-- All residual divergences are evaluated on a single pair of posterior
tables. The transport, second-output and two path estimates remain. -/
theorem six_regimes_of_rows (p : Data)
    (h : ∀ a : Choice p, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∀ᶠ g in 𝓝[>] (0:ℝ), FrameResidual.Needs a δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  apply six_regimes_of_estimates p
  intro a
  obtain ⟨δ,hδ,hd,he⟩ := h a
  exact ⟨δ,hδ,hd,he.mono fun _ hh => FrameResidual.estimates a hh⟩

end Six
