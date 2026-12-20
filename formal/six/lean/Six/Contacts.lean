import Six.Basic

noncomputable section
namespace Six
open Real Filter Topology

abbrev Params := ℝ × ℝ × ℝ
abbrev Plane := ℝ × ℝ

def priceBase (h : ℝ) : Params := (0, (exp 1)⁻¹, h)
def h0 (θ : ℝ) := exp ((2*(1-θ)/(2-θ))*log (exp 1-1))
def mixBase (θ : ℝ) : Plane := (0,θ)
def spanH := Set.Icc (1 : ℝ) (exp 1 - 1)

structure Shared (z r : Params → ℝ) : Prop where
  regular : ∀ h ∈ spanH, ∀ᶠ u in 𝓝 (priceBase h),
    ContDiffAt ℝ 1 z u ∧ ContDiffAt ℝ 1 r u ∧
    u.2.1 = (1-2*u.1*u.2.2)/Z u.1 (z u) (r u)+u.1*u.2.2*(1+u.1)/K u.1 (z u) ∧
    0 = (1-2*u.1*u.2.2)/Z u.1 (z u) (r u)-1/(1+u.1*r u)+u.2.2*(1+u.1)/(1+(1+u.1)*r u)
  initial : ∀ h ∈ spanH, ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹,h),
    z (0,p) = 1/p.1 ∧ r (0,p) = p.2/(1-p.1)-1

structure Single (s t : Params → ℝ) : Prop where
  regular : ∀ h ∈ spanH, ∀ᶠ u in 𝓝 (priceBase h),
    ContDiffAt ℝ 1 s u ∧ ContDiffAt ℝ 1 t u ∧
    u.2.1 = (1-u.1*u.2.2)/Zs u.1 (s u) (t u) +
      u.1*u.2.2*(1/(s u+u.1+t u)+1/(s u+u.1^2)-1/(s u+u.1)) ∧
    u.2.1 = u.1*(1-u.1*u.2.2)/Zs u.1 (s u) (t u)+u.2.2/(s u+u.1+t u)
  initial : ∀ h ∈ spanH, ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹,h),
    s (0,p) = 1/p.1 ∧ t (0,p) = (p.2-1)/p.1

structure Curve (α h z r s t : Plane → ℝ) : Prop where
  regular : ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 (mixBase θ),
    ContDiffAt ℝ 1 α u ∧ ContDiffAt ℝ 1 h u ∧ ContDiffAt ℝ 1 z u ∧
    ContDiffAt ℝ 1 r u ∧ ContDiffAt ℝ 1 s u ∧ ContDiffAt ℝ 1 t u ∧
    Tie u.1 u.2 (α u) (h u) (z u) (r u) (s u) (t u)
  initial : ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ᶠ v in 𝓝 θ,
    α (0,v) = (exp 1)⁻¹ ∧ h (0,v) = h0 v ∧ z (0,v) = exp 1 ∧
    r (0,v) = h0 v / (1-(exp 1)⁻¹)-1 ∧ s (0,v) = exp 1 ∧ t (0,v) = exp 1*(h0 v-1)

end Six
