import Six.SyncHotPartner
import Six.SyncHotCoupling
import Six.SyncHotPadding
import Six.SyncHotReading
import Six.SyncHotScore
import Six.SyncJoinChoices
import Six.SyncJoinObserved

/-! Continuation of the low conditional divergence from the heated
synchronized reading to an isotropic hot observation. The logarithmic
Sobolev inequality at the earlier reading pays for this divergence
using the projected score cost. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real SyncJoin GaussianInputs FrameLabel

variable {n m : ℕ} (X Z : Word (n+m)) (B : Z.I → Space n) (u : ℝ)
    (S : Finset (Fin (n+m))) (T : Fin (n+m) → ℝ)
    {k H P : ℝ}

local notation "V" => highProfile n m u
local notation "A" => axes (n+m)
local notation "p" => ShiftLaw.mix X.p Z.p

set_option maxHeartbeats 600000 in
theorem continuation (hp : 0 < P) (hk : 0 < k) (hh : k+1 ≤ H)
    (hT : ∀ i, 0 < T i) (ht : ∀ i, 1.6*V i ≤ T i)
    (hH : ∀ i, T i + V i + 1 ≤ H)
    (hs : ∀ i ∈ S, T i = k) (hz : ∀ i : Fin m, Fin.natAdd n i ∉ S) :
    hot X.p.dist (project A S ∘ X.X) (project A Sᶜ ∘ X.X) P H ≤
      2 * (CostLow.divergence (LowConditional.joint A p (both X Z B u) S T) (P+k)).toReal +
      ((∫ a, ‖B a‖^2 ∂Z.p.dist) + 2.6*u^2*Setup.highLoss n m Z) := by
  obtain ⟨ρ,hρ,h₁,h₂,hi,hc⟩ := partner Z.p (sndMap n m ∘ Z.X)
  have he := cost X Z B u h₁ hi hc
  exact (measured S T V p (both X Z B u) X.p X.X (before_law X Z B u h₁)
    (after_law X Z u h₂) he.1 hp hk hh (highProfile_nonneg u) hT ht hH hs
    (highProfile_zero S u hz)).trans (add_le_add le_rfl he.2)

variable (s : Setup n m) (lam w β : ℝ)
local notation "K" => s.directHeat lam w
local notation "O" => s.oppositeHeat lam w
local notation "U" => s.pairInput lam X Z w

set_option maxHeartbeats 650000 in
theorem score_bound {g C : ℝ}
    (hw : w ∈ s.span) (hb : 1 ≤ β) (hp : 0 < P) (hg : 0 ≤ g)
    (hz : ∀ i : Fin m, Fin.natAdd n i ∉ S) (hk : 0 < k) (hk' : k ≤ 1)
    (hs : ∀ i ∈ S, K i = k)
    (hh : ∀ i ∈ S, s.firstScale lam w i = K i/P)
    (hr : ∀ i ∈ S, s.priceRate lam w i * K i = g) (hu : 0 ≤ u)
    (hv : ∀ i : Fin m, K (Fin.natAdd n i) / O (Fin.natAdd n i) = u^2)
    (hl : ∀ i : Fin n, K (Fin.castAdd m i)/O (Fin.castAdd m i) ≤ C*s.a i)
    (hc : 2.6*u^2 ≤ C) (ht : ∀ i, 1.6*V i ≤ K i + β)
    (ht' : ∀ i, K i + β + V i + 1 ≤ 3*β) :
    g/P * (hot X.p.dist (project A S ∘ X.X) (project A Sᶜ ∘ X.X) P (3*β) -
      C*(SyncLabel.power s.L Z + Setup.highLoss n m Z)) ≤ s.scoreCost lam X Z β S w := by
  have hK := s.positive_direct lam hw
  have hO := s.positive_opposite lam hw
  have hβ : 0 ≤ β := zero_le_one.trans hb
  have hT (i) : 0 < temps K β i := add_pos_of_pos_of_nonneg (hK i) hβ
  have hV : raw U K = both X Z (lowPart s lam w Z) u :=
    reading_eq s lam w X Z hK hO hu hv
  have he := continuation X Z (lowPart s lam w Z) u S (temps K β) hp
    (add_pos_of_pos_of_nonneg hk hβ) (H := 3*β) (by linarith only [hk',hb])
    hT ht ht' (fun i a => by rw [temps,hs i a]) hz
  rw [← hV] at he
  have hn : 0 ≤ Setup.highLoss n m Z := by unfold Setup.highLoss marginal; positivity
  have hd := add_le_add (low_cost s lam w Z hK hO hl) (mul_le_mul_of_nonneg_right hc hn)
  rw [← mul_add] at hd
  refine le_trans ?_ (lsi U K β hK hβ p P S (s.firstScale lam w) (s.priceRate lam w)
    hp hg hs hh hr)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hg hp.le)
  exact sub_le_iff_le_add.mpr (he.trans (add_le_add le_rfl hd))

end Six.SyncHot

namespace Six.SyncJoin.Setup.Bounds
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set FrameLabel

variable {n m : ℕ} {s : Setup n m} {b : Base} {r : Margin b}
  {ε : ℝ} {a : Accuracy r ε} {S : Finset (Fin (n+m))}
  {P β δ A M C σ : ℝ} {I : Set ℝ} {g : ℝ → ℝ}

set_option maxHeartbeats 600000 in
theorem score (h : s.Bounds a S P β δ A M C I g σ) (X Z : Word (n+m))
    {w : ℝ} (hw : w ∈ I) :
    g w/P * (SyncJoin.hot X.p.dist (project (axes (n+m)) S ∘ X.X)
      (project (axes (n+m)) Sᶜ ∘ X.X) P (3*β) -
      C*(SyncLabel.power s.L Z + Setup.highLoss n m Z)) ≤ s.scoreCost r.lam X Z β S w := by
  obtain ⟨k,u,hk,hk',hg,hu,hs,hh,hr,hv,hl,hc,ht,ht'⟩ := h.hot w hw
  have hz : ∀ i : Fin m, Fin.natAdd n i ∉ S := fun i hi =>
    (Finset.disjoint_left.mp (split_axes n m).1) (h.low hi)
      (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact SyncHot.score_bound X Z u S s r.lam w β (h.inside hw) h.beta h.power hg hz
    hk hk' hs hh hr hu hv hl hc ht ht'

end Six.SyncJoin.Setup.Bounds
