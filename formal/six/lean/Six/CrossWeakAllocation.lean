import Six.CrossWeakScales

/-!
# Noise used and restored in the three blocks

The scalar B and A formulas apply on each matched axis. The first
block takes a cosine, the middle block takes the weak noise variance
of the other sender. The last block is isotropic.
-/

noncomputable section
namespace Six.CrossWeak

open Real Comparison PhasePrice WeakNoise

variable (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

local notation "A" => dA k v b
local notation "E" => dE v b
local notation "V" => variance k v b
local notation "t" => b.d/2
local notation "P" => P0 v.g v.s

def VB := V - v.s
def VA (h : ℝ) := t + A^2 * k.θ - A^2 * v.g * ((v.t + V) - h)
def VE := t - E^2 * (v.g * v.r + v.z)

def usedB (c : ℝ) := v.g * (k.θ + 2 * (P + k.θ)) * c^2
def usedA (h : ℝ) := A^2 * v.g * h
def usedE := v.g * (2 * exp 1 * b.ell - E^2 * (v.g * v.r))

def leftB (c : ℝ) := VB k v b - usedB k v c
def leftA := t + A^2 * k.θ - A^2 * v.g * (v.t + V)
def leftE := t - E^2 * (v.z + (1 - v.g) * (v.g * v.r)) - 2 * v.g * exp 1 * b.ell

theorem signal_reference (hv : Valid v δ) : v.g * P = v.s :=
  mul_div_cancel₀ _ hv.hg.ne'

theorem splitB (c : ℝ) : usedB k v c + leftB k v b c = VB k v b := by
  unfold leftB
  ring

theorem splitA (h : ℝ) : usedA k v b h + leftA k v b = VA k v b h := by
  unfold usedA leftA VA
  ring

theorem splitE : usedE v b + leftE v b = VE v b := by
  unfold usedE leftE VE
  ring

/-- After forming the high observation at heat 2t, the added common
variance gives a total scalar heat of 2 exp(1) ℓ. -/
def added := 2 * exp 1 * b.ell - b.d

theorem added_pos : 0 < added b := by
  have he := mul_le_mul_of_nonneg_left b.η_le (exp_pos 1).le
  unfold added Heats.d
  linarith only [he,exp_one_lt_three,(ell_bounds b).1]

variable {u : ℝ}

/-- The noise used by the first scaled high observation, including
the pilot variance. -/
theorem formB (hv : Valid v δ) (hu : u^2 = v.g) (c : ℝ) :
    (u / A * c)^2 * (b.d + A^2 * k.θ + added b) = usedB k v c := by
  have h := dA_identity k v b hv
  have hp := dA_pos k v b hv
  rw [mul_pow,div_pow,hu,added,usedB]
  field_simp
  linear_combination -2 * v.g * c^2 * h

theorem formA (hu : u^2 = v.g) (h : ℝ) : (u * A)^2 * h = usedA k v b h := by
  rw [usedA,mul_pow,hu,mul_comm v.g]

theorem formE (hu : u^2 = v.g) :
    u^2 * (b.d - E^2 * (v.g * v.r) + added b) = usedE v b := by
  rw [hu,usedE,added]
  ring

/-- The replacement Gaussian in the two high blocks has variance
three before the common scaling. -/
theorem restoreB (hv : Valid v δ) (hu : u^2 = v.g) {c s : ℝ} (h : s^2 + c^2 = 1) :
    (u / A * c)^2 * (3 * exp 1 * b.ell) + leftB k v b c = V - v.s * s^2 := by
  have he : (u / A * c)^2 * (3 * exp 1 * b.ell) = v.g * c^2 * (3 * (P + k.θ)) := by
    have hp := dA_pos k v b hv
    rw [mul_pow,div_pow,hu,mul_assoc (3:ℝ),← dA_identity k v b hv]
    field_simp
  rw [he,leftB,VB,usedB]
  linear_combination v.s * h + c^2 * (signal_reference v hv)

theorem restoreA (hu : u^2 = v.g) :
    (u * A)^2 * (v.t + V) + leftA k v b = t + A^2 * k.θ := by
  rw [mul_pow,hu,leftA]
  ring

theorem restoreE (hv : Valid v δ) (hu : u^2 = v.g) :
    u^2 * (3 * exp 1 * b.ell) + leftE v b = t - E^2 * (v.g * v.r) := by
  rw [hu,leftE]
  have h := dE_identity v b hv
  -- The subtraction in the high observation must use x = g r.
  linarith only [h]

end Six.CrossWeak
