import Six.Comparison

/-! # The four costs of the second output estimate

The low observation is replaced by the pilot. Its conditional
divergence also pays for the two disclosures. The direct observation
uses the prediction and innovation errors together. The third term
is the signed change of entropy along the amplitude path. The last
one compares the two frames after disclosure.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice

def d (g : ℝ) := 1 / (√g * √(√g))

def v₀ (θ d : ℝ) := (1/(1-θ)+1/d)⁻¹

def low (k : Constants) (v : Reference) (T : ℝ) :=
  v.g * CL v.p * T / (k.θ - v.g * CL v.p) + T + T

def direct (k : Constants) (v : Reference) (E : ℝ) :=
  2*v.g*E/(P0 v.g v.s+v.g) + 2*v.g*E/(k.θ-v.g)

def rotation (k : Constants) (v : Reference) (f : Frame) (j : Row) :=
  (1/v₀ k.θ (d v.g)-1)*f.B + j.eB/v₀ k.θ (d v.g)

def cost (k : Constants) (v : Reference) (f : Frame) (j : Row) (T E A : ℝ) :=
  low k v T + direct k v E + A + rotation k v f j

def M (v : Reference) (i j : Row) := i.J + residual v i j + i.R

def budget (v : Reference) (f : Frame) (i j : Row) :=
  M v i j + M v j i + v.g*f.B

variable {k : Constants} {v : Reference} {f : Frame} {i j : Row} {δ : ℝ}

theorem M_nonneg (hg : 0 < v.g) : 0 ≤ M v i j :=
  add_nonneg (add_nonneg i.hJ (residual_nonneg v i j hg)) i.hR

theorem M_bounds (hg : 0 < v.g) : i.eB ≤ M v i j ∧ i.R ≤ M v i j ∧
    i.J + residual v i j ≤ M v i j := by
  have h := residual_nonneg v i j hg
  refine ⟨?_, le_add_of_nonneg_left (add_nonneg i.hJ h), le_add_of_nonneg_right i.hR⟩
  unfold M Comparison.residual
  linarith only [i.hJ, j.heB, i.hR, mul_nonneg hg.le (add_nonneg i.hDstar j.hDstar)]

theorem budget_bounds (hg : 0 < v.g) : 0 ≤ budget v f i j ∧
    M v i j ≤ budget v f i j ∧ M v j i ≤ budget v f i j ∧
    v.g*f.B ≤ budget v f i j := by
  have h₁ := M_nonneg (i := i) (j := j) hg
  have h₂ := M_nonneg (i := j) (j := i) hg
  have h₃ := mul_nonneg hg.le f.hB
  unfold budget
  exact ⟨by positivity,by linarith only [h₂,h₃],by linarith only [h₁,h₃],
    le_add_of_nonneg_left (add_nonneg h₁ h₂)⟩

theorem powers {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) :
    g ≤ √g ∧ √g ≤ √(√g) ∧ √(√g) ≤ 1 := by
  have hs : √g ≤ 1 := by simpa using sqrt_le_sqrt hg'
  exact ⟨by simpa only [sq_sqrt hg.le] using (show (√g)^2 ≤ √g by rw [sq]; exact mul_le_of_le_one_left (sqrt_nonneg g) hs),
    by simpa only [sq_sqrt (sqrt_nonneg g)] using
      (show (√(√g))^2 ≤ √(√g) by rw [sq]; exact mul_le_of_le_one_left (sqrt_nonneg _) (by simpa using sqrt_le_sqrt hs)),
    by simpa using sqrt_le_sqrt hs⟩

theorem d_pos {g : ℝ} (hg : 0 < g) : 0 < d g := by unfold d; positivity

theorem d_bounds {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) :
    1/d g = √g * √(√g) ∧ 1/d g ≤ √(√g) ∧ g * (1+d g) ≤ 2*√(√g) := by
  obtain ⟨h₁,h₂,h₃⟩ := powers hg hg'
  have he : 1/d g = √g * √(√g) := by simp [d]
  have hf : g * d g = √(√g) := by
    rw [d, ← mul_div_assoc, mul_one, div_eq_iff (by positivity : √g * √(√g) ≠ 0)]
    rw [mul_left_comm, ← sq, sq_sqrt (sqrt_nonneg g), ← sq, sq_sqrt hg.le]
  refine ⟨he, he.trans_le (mul_le_of_le_one_left (sqrt_nonneg _) (h₂.trans h₃)),?_⟩
  rw [mul_add,mul_one,hf]
  linarith only [h₁,h₂]

end Six.OutputError
