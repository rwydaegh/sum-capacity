import Six.TerminalRows
import Six.TerminalAverage

/-!
# The conditional information used by the two paths

The pilot used for the last reading is noisier than the first pilot.
Adding the remaining noise gives the ordinary clean output. All three
readings come from the same table.
-/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter
open scoped Topology

section Costs

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (u : ℝ) {δ : ℝ}
    (hv : Valid v δ) (hu : 0 ≤ u) (hu' : k.θ + u ≤ 1)
    (f : Frame) (i z : Row) (b : Heats) (m : Smoothing k b)

local notation "F" => design d w j x v
local notation "L" => FramePilotRef.loss x d w j v

def Path : Prop :=
  ∀ h : PilotCharge.Record x k (design d w j x v) T.s v i z, ∃ o : Observation,
    Core k v f i z b (fill T u i z b h o) ∧ Nonempty (PathWitness k v f i z b m (fill T u i z b h o))

def record (hi : i.info = T.info) (hb : i.bU = T.cleanInfo 1)
    (hj : i.J = T.change) (hw : T.dev t.r ≤ t.W * residual v i z) :
    PilotCharge.Record x k (design d w j x v) T.s v i z :=
  ⟨t.r,t.δ,t.ξ,t.W,t.r_pos,t.r_small,t.δ_pos,t.ξ_pos,t.ξ_small,t.W_large,
    t.label,t.small,t.private_nonnegative,FrameLabel.reference d w j x v,T.hw,T.hp,T.optimal,
    hi,(output_le_bU x k F T.s t.θ_pos 1).trans_eq hb.symm,
    (drop x k F T.s t.θ_pos t.ξ_pos).trans_eq hj.symm,hw⟩

include hv hu hu' in
theorem discharge (hplus : i.Dplus = L 1) (hD : i.D₁ = T.dev 1)
    (hU : i.bU = T.cleanInfo 1) (hJ : i.J = T.change) (hξ : t.ξ = b.ξ)
    (hi : i.info = T.info)
    (hR : i.R = charge (x := x) (d := d) (w := w) (j := j) (v := v) (k := k) u)
    (hw : T.dev t.r ≤ t.W * residual v i z)
    (h : Path T u f i z b m) :
    ∃ o, SyncFacts k v f i z b o ∧ Nonempty (PathWitness k v f i z b m o) := by
  let a := record T i z hi hU hJ hw
  obtain ⟨o, hc, hp⟩ := h a
  have hj : i.J = T.cleanInfo 1 - T.cleanInfo (1+b.ξ) := by rw [← hξ]; exact hJ
  have heq := trialInfo_mid x k F T.s a t.θ_pos hu (add_pos one_pos b.ξ_pos)
  exact ⟨_,restore T u hv hu hu' f i z b a o hplus hD hU hj hR heq hc,hp⟩

end Costs

section Rows

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats) (m : Smoothing k b)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u ≤ 1)

local notation "f" => common x y k v d
local notation "p₁" => assign (t := t) (x := x) (d := d) (w := width k v.g) (j := false) u hv hu hu' i
local notation "p₂" => assign (t := t) (x := y) (d := d) (w := width k v.g) (j := true) u hv hu hu' j
local notation "i₁" => FrameResidual.measure T U a₁ hv.hg p₁
local notation "i₂" => FrameResidual.measure U T a₂ hv.hg p₂
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂

structure Remaining : Prop where
  transport₁ : Transport k v f r₁ r₂
  transport₂ : Transport k v f r₂ r₁
  output₁ : FrameResidual.Output k v f r₁ r₂
  output₂ : FrameResidual.Output k v f r₂ r₁
  path₁ : Path T u f r₁ r₂ b m
  path₂ : Path U u f r₂ r₁ b m

theorem sufficient (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W) (hξ : t.ξ = b.ξ)
    (h : Remaining x y k v d hv a₁ a₂ T U i j b m u hu hu') :
    FrameResidual.Remaining x y k v d hv a₁ a₂ T U p₁ p₂ b m := by
  have hx : v.g*v.r ≤ 3*v.g := by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le
  have hw₁ := (T.residual_bounds r₁ r₂ rfl hv.hg hδ hW hk
    (T.shared_bound U a₁ a₂ 3 ha₁ ha₂ hv.hg hx le_rfl hδ hsmall hpair)).1
  have hw₂ := (U.residual_bounds r₂ r₁ rfl hv.hg hδ hW hk
    (U.shared_bound T a₂ a₁ 3 ha₂ ha₁ hv.hg hx le_rfl hδ hsmall hpair)).1
  exact ⟨h.transport₁,h.transport₂,h.output₁,h.output₂,
    discharge T u hv hu hu' f r₁ r₂ b m (FramePilotRef.loss₁ x y k v d a₁
      (input₁ x y k v d a₁ i₁ hv T.disclosure) hv).symm rfl rfl rfl hξ rfl rfl hw₁ h.path₁,
    discharge U u hv hu hu' f r₂ r₁ b m (FramePilotRef.loss₂ x y k v d a₂
      (input₂ x y k v d a₂ i₂ hv U.disclosure) hv).symm rfl rfl rfl hξ rfl rfl hw₂ h.path₂⟩

end Rows

variable {p : Data} (a : Choice p)


/-- The last pilot has total noise variance strictly below one. -/
theorem pilot_le : a.k.θ + p.T ≤ 1 := by linarith only [a.pilot]

variable (hT : 0 ≤ p.T)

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
        ∃ i j : Row, Remaining x y a.k v d hv a₁ a₂ T U i j a.b a.m p.T hT (pilot_le a)

theorem estimates {δ g : ℝ} (h : Needs a hT δ g) : FrameResidual.Needs a δ g := by
  intro v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy T U
  obtain ⟨i,j,hij⟩ := h v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d hw hx hy hxy T U
  exact ⟨_,_,sufficient x y a.k v d hv a₁ a₂ T U i j a.b a.m p.T hT (pilot_le a)
    ha₁ ha₂ (a.hδ'.le.trans (by norm_num)) a.unit a.decay hu a.shared rfl hij⟩

end Six.TerminalRows

namespace Six

open Filter Real Set Letters.Operational FrameParameters
open scoped Topology

/-- The measured pilot accounts for both conditional information bounds.
The remaining inequalities are stated in TerminalRows.Remaining and Core. -/
theorem six_regimes_of_pilots (p : Data) (hT : 0 ≤ p.T)
    (h : ∀ a : Choice p, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∀ᶠ g in 𝓝[>] (0:ℝ), TerminalRows.Needs a hT δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  apply six_regimes_of_rows p
  intro a
  obtain ⟨δ,hδ,hd,he⟩ := h a
  exact ⟨δ,hδ,hd,he.mono fun _ hh => TerminalRows.estimates a hT hh⟩

end Six
