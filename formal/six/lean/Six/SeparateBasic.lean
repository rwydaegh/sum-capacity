import Six.Basic

/-! A single scalar Gaussian phase. The total powers b₁, b₂ are scaled
by g² and the private powers v₁, v₂ are in channel units. D includes
the additive normalization 2 log g. -/

noncomputable section
namespace Six.Separate
open Real

structure Valid (g b₁ b₂ v₁ v₂ : ℝ) : Prop where
  v₁_nn : 0 ≤ v₁
  v₂_nn : 0 ≤ v₂
  v₁_le : g^2 * v₁ ≤ b₁
  v₂_le : g^2 * v₂ ≤ b₂

def d (g b v : ℝ) := log ((g+b+g*v)/(1+g*v))
def D (g b₁ b₂ v₁ v₂ : ℝ) := d g b₂ v₁ + d g b₁ v₂
def j (g b c v u : ℝ) := log ((g^2+b+g*c)*(1+v+g*u)/(g+c+g*v)^2)
def J (g b₁ b₂ v₁ v₂ : ℝ) := j g b₁ b₂ v₁ v₂ + j g b₂ b₁ v₂ v₁

/-- Relax the smaller of the two asymmetric sum bounds to their mean. -/
def L (g α b₁ b₂ v₁ v₂ : ℝ) :=
  min (D g b₁ b₂ v₁ v₂) (D g b₁ b₂ v₁ v₂ + J g b₁ b₂ v₁ v₂ / 2) - α*(b₁+b₂)

def W (g α h b₁ b₂ v₁ v₂ : ℝ) :=
  D g b₁ b₂ v₁ v₂ + g*h*J g b₁ b₂ v₁ v₂ - α*(b₁+b₂)

theorem L_le_D (g α b₁ b₂ v₁ v₂ : ℝ) :
    L g α b₁ b₂ v₁ v₂ ≤ D g b₁ b₂ v₁ v₂ - α*(b₁+b₂) :=
  sub_le_sub (min_le_left _ _) le_rfl

variable {g α h b₁ b₂ v₁ v₂ : ℝ}

theorem Valid.b₁_nn (hv : Valid g b₁ b₂ v₁ v₂) : 0 ≤ b₁ :=
  (mul_nonneg (sq_nonneg _) hv.v₁_nn).trans hv.v₁_le

theorem Valid.b₂_nn (hv : Valid g b₁ b₂ v₁ v₂) : 0 ≤ b₂ :=
  (mul_nonneg (sq_nonneg _) hv.v₂_nn).trans hv.v₂_le

theorem Valid.swap (hv : Valid g b₁ b₂ v₁ v₂) : Valid g b₂ b₁ v₂ v₁ :=
  ⟨hv.v₂_nn, hv.v₁_nn, hv.v₂_le, hv.v₁_le⟩

theorem D_swap (g b₁ b₂ v₁ v₂ : ℝ) : D g b₁ b₂ v₁ v₂ = D g b₂ b₁ v₂ v₁ :=
  add_comm _ _

theorem L_swap (g α b₁ b₂ v₁ v₂ : ℝ) : L g α b₁ b₂ v₁ v₂ = L g α b₂ b₁ v₂ v₁ := by
  rw [L, L, D_swap, J, J, add_comm b₁, add_comm (j g b₁ b₂ v₁ v₂)]

theorem L_le_W (h₀ : 0 ≤ g*h) (h₁ : 2*g*h ≤ 1) (α b₁ b₂ v₁ v₂ : ℝ) :
    L g α b₁ b₂ v₁ v₂ ≤ W g α h b₁ b₂ v₁ v₂ := by
  unfold L W
  apply sub_le_sub _ le_rfl
  rcases le_total 0 (J g b₁ b₂ v₁ v₂) with hj | hj
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg h₀ hj))
  · apply (min_le_right _ _).trans
    linarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁) hj]

theorem J_shared (g z r : ℝ) : J g z z r r = JA g z r := by
  unfold J j JA K Z
  rw [← two_mul, show g^2 + z + g*z = g^2 + (1+g)*z by ring,
    show 1+r+g*r = 1+(1+g)*r by ring, show g+z+g*r = z+g*(1+r) by ring]

theorem W_shared (g α h z r : ℝ) : W g α h z z r r = WA g α h z r := by
  rw [W, J_shared, WA, D, d, Z, show g+z+g*r = z+g*(1+r) by ring]
  ring

theorem L_shared_lt {z r : ℝ} (h₁ : 2*g*h < 1) (hj : JA g z r < 0) (α : ℝ) :
    L g α z z r r < WA g α h z r := by
  rw [← W_shared, L, W, J_shared]
  apply sub_lt_sub_right
  apply lt_of_le_of_lt (min_le_right _ _)
  linarith only [mul_pos_of_neg_of_neg (sub_neg.mpr h₁) hj]

end Six.Separate
