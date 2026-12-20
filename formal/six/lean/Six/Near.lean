import Six.Basic

/-! A common neighborhood of the stationary references of the two
phases. Only the power gain and the five specified deviations must be
small. The private power and the weaker common power stay bounded. -/

noncomputable section

namespace Six

open Real

structure Near (δ g α h z r s t : ℝ) : Prop where
  stationary : Stationary g α h z r s t
  slope : |α-(exp 1)⁻¹| < δ
  z_close : |z-exp 1| < δ
  s_close : |s-exp 1| < δ
  h_lo : 1-δ<h
  h_hi : h<exp 1-1+δ
  r_lo : 1/4≤r
  r_hi : r≤3
  t_lo : 0≤t
  t_hi : t≤4

end Six

