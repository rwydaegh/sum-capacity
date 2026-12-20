import Six.Basic

/-! Gaussian reference variances and the logarithmic terms in the three
entropy bounds. Powers here are in the units of the unintended receiver. -/

noncomputable section
namespace Six.PhasePrice
open Real

def P0 (g s : ℝ) := s / g
def C (g s : ℝ) := 1 + P0 g s
def K0 (g s t : ℝ) := P0 g s + g * (1 + t)
def H (g s t : ℝ) := t + g * C g s

def Cs (g r : ℝ) := 1 + g * r
def As (g r : ℝ) := g * r + g * Cs g r
def Bs (g z r : ℝ) := g * r + g + z
def Ls (g z : ℝ) := K g z / g

def CL (p : ℝ) := 1 + p
def KL (g p : ℝ) := p + g * CL p

/-- Reference constants per receiver in the three output estimates,
the clean observation, and the charge for the two power budgets. -/
def full (ni nj nE k0 K₀ H Ls KL : ℝ) :=
  ni * log K₀ + nj * log H + nE * log Ls + k0 * log KL

def second (ni nj nE k0 P₀ g C As KL : ℝ) :=
  ni * log (P₀ + g) + nj * log (g * C) + nE * log As + k0 * log KL

def main (ni nj nE k0 K₀ g C Bs KL : ℝ) :=
  ni * log K₀ + nj * log (g * C) + nE * log Bs + k0 * log KL

def clean (ni nE k0 C Cs CL : ℝ) :=
  ni * log C + nE * log Cs + k0 * log CL

def charge (ni nj nE k0 α₀ α g P₀ Q z p : ℝ) :=
  α₀ * g * (ni * P₀ + nj * Q) + α₀ * nE * z + α * g * k0 * p

variable {g s t z r p a h : ℝ}

theorem g_mul_C (hg : g ≠ 0) (s : ℝ) : g * C g s = s + g := by
  rw [C, P0, mul_add, mul_one, mul_div_cancel₀ _ hg, add_comm]

theorem g_mul_K0 (hg : g ≠ 0) (s t : ℝ) : g * K0 g s t = Zs g s t := by
  rw [K0, P0, mul_add, mul_div_cancel₀ _ hg, Zs, sq, mul_assoc]

theorem H_eq (hg : g ≠ 0) (s t : ℝ) : H g s t = s + g + t := by
  rw [H, g_mul_C hg, add_comm]

theorem g_mul_P0_add (hg : g ≠ 0) (s : ℝ) : g * (P0 g s + g) = s + g^2 := by
  rw [P0, mul_add, mul_div_cancel₀ _ hg, sq]

theorem Bs_eq (g z r : ℝ) : Bs g z r = Z g z r := by
  unfold Bs Z
  ring

theorem As_eq (g r : ℝ) : As g r = g * (1 + (1+g)*r) := by
  unfold As Cs
  ring

theorem KL_eq (g p : ℝ) : KL g p = (1+g)*p + g := by
  unfold KL CL
  ring

/-- Equivalence of the two units for the phase with one private sender. -/
theorem single (hg : g ≠ 0) (α₀ h s t : ℝ) :
    log (g * K0 g s t) +
      g * h * log (H g s t * (P0 g s + g) / (g * C g s * K0 g s t)) -
      α₀ * g * (P0 g s + t) = WS g α₀ h s t := by
  have he : H g s t * (P0 g s + g) / (g * C g s * K0 g s t) =
      (s+g+t) * (s+g^2) / ((s+g) * Zs g s t) := by
    rw [← mul_div_mul_left _ _ hg, mul_left_comm g (H g s t), mul_left_comm g (g * C g s),
      H_eq hg, g_mul_P0_add hg, g_mul_C hg, g_mul_K0 hg]
  rw [he, g_mul_K0 hg, mul_assoc α₀, mul_add g, P0, mul_div_cancel₀ _ hg]
  rfl

/-- Equivalence of the two units for the shared phase. -/
theorem shared (hg : g ≠ 0) (α₀ h z r : ℝ) :
    2 * (log (Bs g z r / Cs g r) + g * h * log (Ls g z * As g r / Bs g z r ^ 2)
      - α₀ * z) = WA g α₀ h z r := by
  rw [Bs_eq, As_eq, Ls, ← mul_assoc (K g z / g), div_mul_cancel₀ _ hg]
  unfold Cs WA JA
  ring

theorem low (g α p : ℝ) :
    2 * (log (KL g p / CL p) - α * g * p) = WL g α p := by
  rw [KL_eq]
  rfl

/-- The two receivers see one high coordinate and one low coordinate
in opposite order on a direction of type S. -/
theorem single_logs (α₀ : ℝ) (hg : 0 < g) (hs : 0 < s) (ht : 0 ≤ t) (ha : a = g*h) :
    a * (log (K0 g s t) + log (H g s t)) +
    a * (log (P0 g s + g) + log (g * C g s)) +
    (1 - 2*a) * (log (K0 g s t) + log (g * C g s)) -
    log (C g s) - α₀ * g * (P0 g s + t) = WS g α₀ h s t := by
  have hp : 0 < P0 g s := div_pos hs hg
  have hc : 0 < C g s := by unfold C; positivity
  have hk : 0 < K0 g s t := by unfold K0; positivity
  have hh : 0 < H g s t := by unfold H; positivity
  rw [← single hg.ne', ha, log_mul hg.ne' hk.ne', log_div (by positivity) (by positivity),
    log_mul hh.ne' (by positivity), log_mul (mul_pos hg hc).ne' hk.ne', log_mul hg.ne' hc.ne']
  ring

theorem shared_logs (α₀ : ℝ) (hg : 0 < g) (hz : 0 < z) (hr : 0 ≤ r) (ha : a = g*h) :
    a * (2 * log (Ls g z)) + a * (2 * log (As g r)) +
    (1 - 2*a) * (2 * log (Bs g z r)) -
    2 * log (Cs g r) - 2 * α₀ * z = WA g α₀ h z r := by
  have hc : 0 < Cs g r := by unfold Cs; positivity
  have hb : 0 < Bs g z r := by unfold Bs; positivity
  have hl : 0 < Ls g z := by unfold Ls K; positivity
  have ha' : 0 < As g r := by unfold As; positivity
  rw [← shared hg.ne', ha, log_div hb.ne' hc.ne', log_div (by positivity) (by positivity),
    log_mul hl.ne' ha'.ne', log_pow]
  push_cast
  ring

theorem low_logs (a α : ℝ) (hg : 0 < g) (hp : 0 ≤ p) :
    a * (2 * log (KL g p)) + a * (2 * log (KL g p)) +
    (1 - 2*a) * (2 * log (KL g p)) - 2 * log (CL p) -
    2 * α * g * p = WL g α p := by
  have hc : 0 < CL p := by unfold CL; positivity
  have hk : 0 < KL g p := by unfold KL; positivity
  rw [← low, log_div hk.ne' hc.ne']
  ring

/-- Weight the three estimates at each receiver, subtract the clean
observations and both power charges, and collect the exact phase prices.
The formula also covers empty blocks. -/
theorem aggregate (ni nj nE k0 α₀ α : ℝ)
    (hg : 0 < g) (hs : 0 < s) (ht : 0 ≤ t) (hz : 0 < z) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (ha : a = g*h) :
    a * (full ni nj nE k0 (K0 g s t) (H g s t) (Ls g z) (KL g p) +
         full nj ni nE k0 (K0 g s t) (H g s t) (Ls g z) (KL g p)) +
    a * (second ni nj nE k0 (P0 g s) g (C g s) (As g r) (KL g p) +
         second nj ni nE k0 (P0 g s) g (C g s) (As g r) (KL g p)) +
    (1 - 2*a) * (main ni nj nE k0 (K0 g s t) g (C g s) (Bs g z r) (KL g p) +
                 main nj ni nE k0 (K0 g s t) g (C g s) (Bs g z r) (KL g p)) -
    (clean ni nE k0 (C g s) (Cs g r) (CL p) +
     clean nj nE k0 (C g s) (Cs g r) (CL p)) -
    (charge ni nj nE k0 α₀ α g (P0 g s) t z p + charge nj ni nE k0 α₀ α g (P0 g s) t z p) =
      (ni + nj) * WS g α₀ h s t + nE * WA g α₀ h z r + k0 * WL g α p := by
  rw [← single_logs α₀ hg hs ht ha, ← shared_logs α₀ hg hz hr ha, ← low_logs a α hg hp]
  unfold full second main clean charge
  ring

end Six.PhasePrice
