import Six.HighParameters
import Six.HighSetup
import Six.SyncHotReorderTarget

/-! # The common coordinates of the two pilots meet the score hypotheses -/

noncomputable section
namespace Six.MeanDegrade

open Real Comparison Letters.Channel SyncJoin SyncComplement PhasePrice TerminalRows FrameParameters

variable {B R : ℝ} {C : Setup.Calibration B R} (u : Setup.Schedule C)
  {k : Constants} {v : Reference} {b : Heats} {δ : ℝ}
  {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
  (w : ℝ) (j : Bool) (x : Word n) (hv : Valid v δ)
  (h : Limits k v b u.M (min u.δ u.T) C.margin)

local notation "s" => clocks u d w j x hv h
local notation "S" => SyncHot.lowPositions (lowSet x d w j v)
local notation "τ" => heat (largest k v b)
local notation "t₀" => v.g*CL v.p + 2*τ

theorem actual_target (hl : u.Long) (he : b.η₀ < u.δ/exp 1) :
    u.Target s S (v.p+k.θ) t₀ := by
  obtain ⟨hlow,hs⟩ := SyncHot.target x d w j k v b s τ rfl rfl
  have hp : 0 < v.g*CL v.p := mul_pos hv.hg (add_pos one_pos hv.hp)
  have hc := hl.cover (clocks_fit u d w j x hv h he)
  exact ⟨hc,h.common_large,add_pos hp (mul_pos zero_lt_two h.warm),
    (add_le_add (le_max_right _ _) (le_refl _)).trans_lt (h.start.trans_le (min_le_left _ _)),
    hlow,hs⟩

theorem actual_bounds (hl : u.Long) (he : b.η₀ < u.δ/exp 1) (q : u.Price)
    (hN : q.N ≤ u.M) :
    (s).Bounds C.accuracy S (v.p+k.θ) q.β q.δ (Setup.weightCap u.r)
      (Setup.ceiling C.margin.lam) (3*(Setup.ceiling C.margin.lam / Setup.lowerHeat u.r))
      (Setup.patch u.r) (Setup.Schedule.gain s (v.p+k.θ) t₀) (Setup.lowerHeat u.r) :=
  (actual_target u d w j x hv h hl he).bounds q hN

end Six.MeanDegrade
