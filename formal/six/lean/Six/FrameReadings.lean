import Six.FramePower
import Six.Comparison

/-!
# Energy terms in the comparison on a pair of finite words

Fill the dimensions, excess powers, output entropy and clean entropy
from the actual frames. The remaining fields record the individual
information estimates and the angular loss.
-/

noncomputable section
namespace Six.FrameReadings

open Letters.Channel Frames FrameCov Comparison PhasePrice

variable {n : ℕ} (x y : Word n) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g)) (δ : ℝ)
    {B : ℝ} (hB : 0 ≤ B)

/-- Frame counts, including the planes using a common pair of axes. -/
def frame : Frame where
  nE := nE d δ
  k₀ := k₀ d δ
  u := u d δ
  B := B
  hu := Nat.cast_nonneg _
  huE := Nat.cast_le.mpr (le_min_iff.mp (u_le d δ)).1
  huL := Nat.cast_le.mpr (le_min_iff.mp (u_le d δ)).2
  hB := hB

/-- Assign the measured powers and full-word entropies to a receiver.
The other fields keep their input values. -/
def receiver (f : Frame) (a : ℝ) (i : Row) (nA nB : ℕ) (A B E L : ℝ) : Row :=
  { i with
    n := nA
    hn := Nat.cast_nonneg _
    mom := { i.mom with
      p := A - nA * P0 v.g v.s
      b := B - nB * v.t
      pi := v.g * E - f.nE * v.z
      l := L - f.k₀ * v.p }
    Y := (x.join y a).H v.g
    O := x.H 1 }

def row₁ (a : ℝ) (i : Row) : Row :=
  let q := power₁ x y d δ
  receiver x y v (frame x y v d δ hB) a i (n₁ d δ) (n₂ d δ)
    (q true false) (q false true) (q true true) (q false false)

def row₂ (b : ℝ) (j : Row) : Row :=
  let q := power₂ x y d δ
  receiver y x v (frame x y v d δ hB) b j (n₂ d δ) (n₁ d δ)
    (q false true) (q true false) (q true true) (q false false)

variable (a b : ℝ) (i j : Row)

theorem dimensions :
    (row₁ x y v d δ hB a i).n + (row₂ x y v d δ hB b j).n +
      (frame x y v d δ hB).nE + (frame x y v d δ hB).k₀ = n := by
  have hd := Frames.dimensions d δ
  rw [show Module.finrank ℝ (Space n) = n by simp [Space]] at hd
  change (n₁ d δ : ℝ) + n₂ d δ + nE d δ + k₀ d δ = n
  exact_mod_cast hd.symm

theorem high₁ :
    highEnergy v (frame x y v d δ hB) (row₁ x y v d δ hB a i) (row₂ x y v d δ hB b j) =
      v.g * nonLow (power₁ x y d δ) := by
  simp only [highEnergy, row₁, row₂, receiver, nonLow]
  ring

theorem high₂ :
    highEnergy v (frame x y v d δ hB) (row₂ x y v d δ hB b j) (row₁ x y v d δ hB a i) =
      v.g * nonLow (power₂ x y d δ) := by
  simp only [highEnergy, row₁, row₂, receiver, nonLow]
  ring

theorem readings₁ :
    Readings v (frame x y v d δ hB) (row₁ x y v d δ hB a i) (row₂ x y v d δ hB b j) a x y := by
  refine ⟨rfl, rfl, ?_⟩
  rw [high₁, split₁ x y d δ]
  simp only [lowEnergy, row₁, receiver]
  ring

theorem readings₂ :
    Readings v (frame x y v d δ hB) (row₂ x y v d δ hB b j) (row₁ x y v d δ hB a i) b y x := by
  refine ⟨rfl, rfl, ?_⟩
  rw [high₂, split₂ x y d δ]
  simp only [lowEnergy, row₂, receiver]
  ring

theorem high_bound {κ : ℝ} (hg : 0 ≤ v.g) (hc : Capped v.g κ x y) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hk : κ * δ ≤ 1 / 4) :
    let f := frame x y v d δ hB
    let r := row₁ x y v d δ hB a i
    let s := row₂ x y v d δ hB b j
    (r.n + s.n + f.nE)/4 ≤ highEnergy v f r s + highEnergy v f s r := by
  dsimp only
  rw [high₁, high₂, ← mul_add]
  refine le_trans ?_ (geometry_energy x y hg hc hκ hδ hδ' hk d)
  change ((n₁ d δ : ℝ) + n₂ d δ + nE d δ)/4 ≤ _
  linarith only [Nat.cast_nonneg (α := ℝ) (nE d δ)]

end Six.FrameReadings
