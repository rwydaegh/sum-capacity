import Letters.Capacity
import Letters.GaussianInputs
import Letters.CombineChannel

/-! Rates are in nats. The scaled power m is g² times the physical power.
Use natural logarithms and the two real signs independently. -/
noncomputable section
namespace Six
open Real

def K (g z : ℝ) := g^2+(1+g)*z
def Z (g z r : ℝ) := z+g*(1+r)
def Zs (g s t : ℝ) := s+g^2*(1+t)
def JA (g z r : ℝ) := 2*log (K g z * (1+(1+g)*r) / (Z g z r)^2)
def JS (g s t : ℝ) := log ((s+g+t)*(s+g^2) / ((s+g)*Zs g s t))
def WA (g α h z r : ℝ) :=
  2*log (Z g z r/(1+g*r)) + g*h*JA g z r - 2*α*z
def WS (g α h s t : ℝ) :=
  log (Zs g s t) + g*h*JS g s t - α*(s+g*t)
def WL (g α p : ℝ) := 2 * (log (((1+g)*p+g)/(1+p)) - α*g*p)
def solo (g α s : ℝ) := log (s+g^2)-α*s
def middle (θ z s g t : ℝ) := (1-θ)*z+θ/2*(s+g*t)
def mixedRate (g θ z r s t : ℝ) :=
  -log g + (1-θ)*log (Z g z r/(1+g*r)) + θ/2*log (Zs g s t)
def H (g P : ℝ) := 1+(1+g)*P
def x (g P : ℝ) := g^3*P-g+g^2
def star (g : ℝ) := (g⁻¹^3-1)/(1+g)
def noise (g P : ℝ) := log (1+P/(1+g*P))
def division (P : ℝ) := log (1+2*P)/2
def fifth (g P : ℝ) := log (g*H g P/(1+x g P))
def sixth (g P : ℝ) := log (H g P*(1+g)^2/(4*g))/2

structure Stationary (g α h z r s t : ℝ) : Prop where
  z_eq : α = (1-2*g*h)/Z g z r+g*h*(1+g)/K g z
  r_eq : 0 = (1-2*g*h)/Z g z r-1/(1+g*r)+h*(1+g)/(1+(1+g)*r)
  s_eq : α = (1-g*h)/Zs g s t+g*h*(1/(s+g+t)+1/(s+g^2)-1/(s+g))
  t_eq : α = g*(1-g*h)/Zs g s t+h/(s+g+t)

structure Tie (g θ α h z r s t : ℝ) : Prop extends Stationary g α h z r s t where
  price : WA g α h z r = WS g α h s t
  common : (1-θ)*JA g z r + θ*JS g s t = 0

def Achieves (a b P R : ℝ) :=
  (R/2,R/2) ∈ Letters.Operational.region a b P P

end Six
