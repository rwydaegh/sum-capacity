import Six.HighInterval
import Six.HighMargins
import Six.OutputErrorSchedule

/-! # Choosing the noise on the score test after fixing its interval -/

noncomputable section
namespace Six.SyncJoin.Setup

open Filter Set Real MeasureTheory Sync SyncComplement FrameParameters
open scoped Topology

variable {B R : ℝ} {C : Calibration B R}

def weightCap (r : ℝ) := 2*(upperHeat r + 1)^2/lowerHeat r

theorem weightCap_nonneg (r : ℝ) : 0 ≤ weightCap r := by
  unfold weightCap lowerHeat
  positivity

namespace Schedule

variable (u : Schedule C)

abbrev Price := Prices C.accuracy (weightCap u.r) (ceiling C.margin.lam)
  (lowerHeat u.r) (volume.real (patch u.r))

theorem has_price : Nonempty u.Price :=
  prices _ _ _ _ _ (weightCap_nonneg _) (by unfold ceiling; positivity)
    (by unfold lowerHeat; positivity) ENNReal.toReal_nonneg

def Long : Prop :=
  ∀ P t d : ℝ, u.M ≤ P → 0 < t → t < u.δ → 0 < d → d < u.δ →
    Extended u.r P u.T t d (exp 1-d)

include u in
theorem enlarge : ∃ v : Schedule C, v.Long ∧ ∃ q : v.Price, q.N ≤ v.M := by
  have hr : 0 < u.r := (by norm_num : (0:ℝ) < 4).trans u.hr
  obtain ⟨N,e,hN,he,hfit⟩ := regime_box
    (f := fun P t d => Extended u.r P u.T t d (exp 1-d)) (extended hr u.hT)
  obtain ⟨q⟩ := u.has_price
  let v : Schedule C := { u with
    M := max (max u.M N) q.N
    δ := min u.δ e
    hM := hN.trans_le ((le_max_right _ _).trans (le_max_left _ _))
    hδ := lt_min u.hδ he
    fits := fun P t d hp ht ht' hd hd' => u.fits P t d
      ((le_max_left _ _).trans ((le_max_left _ _).trans hp)) ht
      (ht'.trans_le (min_le_left _ _)) hd (hd'.trans_le (min_le_left _ _)) }
  refine ⟨v,?_,q,le_max_right _ _⟩
  intro P t d hp ht ht' hd hd'
  exact hfit P t d ((le_max_right _ _).trans ((le_max_left _ _).trans hp)) ht
    (ht'.trans_le (min_le_right _ _)) hd (hd'.trans_le (min_le_right _ _))

def data (q : u.Price) : Data where
  c := C.margin.c
  C₁ := 768*C.margin.C
  endNoise := C.margin.ξ
  H := 3*q.β
  T := u.T
  ηmax := u.δ/exp 1
  rmax η := η/8
  pair _ := 0
  late _ _ := 1
  error ξ _ _ θ _ γ := OutputError.constant θ u.T γ ξ 1
  hc := C.margin.c_pos
  hc' := sub_pos.mp C.margin.gap.1
  hC := mul_nonneg (by norm_num) C.margin.C_pos.le
  hend := C.margin.ξ_pos
  hH := mul_pos (by norm_num) (one_pos.trans_le q.hβ)
  hT := u.hT'
  hη := div_pos u.hδ (exp_pos _)
  hr _ h := div_pos h (by norm_num)

end Schedule
end Six.SyncJoin.Setup
