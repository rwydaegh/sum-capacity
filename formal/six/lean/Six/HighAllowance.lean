import Six.HighPrice
import Six.WeakPaths

/-! # Choosing the three error constants last

The fixed heats and the pilot define the coefficients for both
transport estimates. Increasing the three error constants changes
none of the earlier choices.
-/

noncomputable section
namespace Six.FrameParameters.Choice

open Comparison Comparison.TwoRows HighShared

variable {p : Data} (a : Choice p)

def raiseCosts (L M F : ℝ) : Choice p :=
  let k : Constants := { a.k with
    low := max a.k.low L
    weak := max a.k.weak M
    fine := max a.k.fine F
    low_nonneg := a.k.low_nonneg.trans (le_max_left _ _)
    weak_nonneg := a.k.weak_nonneg.trans (le_max_left _ _)
    fine_nonneg := a.k.fine_nonneg.trans (le_max_left _ _) }
  let m : Smoothing k a.b := ⟨a.m.warm,a.m.late,a.m.warm_nonneg,a.m.late_nonneg,
    a.m.pilot_small,a.m.pilot_pos,a.m.width,a.m.time,a.m.angle⟩
  ⟨k,a.b,m,a.r,a.δ,a.fixed,a.gap,a.angle,a.absorb,a.terminal,a.pilot,a.width,
    a.hr,a.hr',a.rmax,a.hδ,a.hδ',a.warm,a.unit,a.shared,a.pair,a.decay,a.late,
    a.information,a.rates.1.trans (le_max_left _ _),a.rates.2.1.trans (le_max_left _ _),
    a.rates.2.2.trans (le_max_left _ _)⟩

def firstPrice := HighShared.price a.k a.b a.m.warm

def lowPrice := a.firstPrice + (a.b.D-1)/(1-(a.k.θ+p.T)) + 2*a.k.res

def weakPrice := 2*(1+a.k.ε⁻¹)*(1+(a.b.D+19)/(a.b.d/2))*
  (640+42*(a.b.d/2)*a.firstPrice)

def priced (F : ℝ) := a.raiseCosts a.lowPrice a.weakPrice F

theorem priced_low (F : ℝ) : (a.priced F).lowPrice ≤ (a.priced F).k.low :=
  le_max_right a.k.low a.lowPrice

theorem priced_weak (F : ℝ) : (a.priced F).weakPrice ≤ (a.priced F).k.weak :=
  le_max_right a.k.weak a.weakPrice

theorem priced_fine (F : ℝ) : F ≤ (a.priced F).k.fine :=
  le_max_right a.k.fine F

theorem fit (h : a.lowPrice ≤ a.k.low)
    {v : Reference} (hu : v.g*v.r ≤ 1) :
    a.firstPrice+(a.b.D-1)/(1-(a.k.θ+p.T))+(1+v.g*v.r)*a.k.res ≤ a.k.low :=
  le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [hu] : 1+v.g*v.r ≤ 2) a.k.res_nonneg)) h

end Six.FrameParameters.Choice
