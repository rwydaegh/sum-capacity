import Six.CrossWeakPhysical
import Six.CrossWeakRoute
import Six.CrossWeakIndex

/-! # The rescaled observation of the interfering sender has the rotated signal -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Finset Frames FrameCov FrameBridge Comparison WeakNoise
  FrameLabel FineRotation Real DirectSim
open scoped Classical RealInnerProductSpace

variable {ι : Type} (S : Finset ι)

theorem take_congr {f g : ι → ℝ} (h : ∀ i ∈ S, f i = g i) : take S f = take S g := by
  ext i
  exact h _ ((Fintype.equivFin S).symm i).property

theorem take_smul (a : ℝ) (f : ι → ℝ) : a • take S f = take S (fun i => a * f i) := rfl

theorem take_diag (r : Fin (Fintype.card S) → ℝ) (w f : ι → ℝ)
    (h : ∀ i, r i = w ((Fintype.equivFin S).symm i).val) :
    diag (DirectSim.basis (Fintype.card S)) r (take S f) =
      take S (fun i => w i * f i) := by
  ext i
  have he := diag_inner (DirectSim.basis (Fintype.card S)) r i (take S f)
  rw [h] at he
  simp only [DirectSim.basis,EuclideanSpace.basisFun_inner] at he
  exact he

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (a c₀ : ℝ)

def highFactor (i : d.Index) := if tag d w i = (true,true) then c₀ else a

theorem high_take (z : Space n) :
    highSignal d w j a c₀ z = take (parts d w (!j))
      (fun i => highFactor d w a c₀ i * ⟪FrameLabel.direct d w (!j) i,z⟫) := by
  exact take_diag _ (DirectSim.scale d w j a c₀) (highFactor d w a c₀)
    (fun i => ⟪FrameLabel.direct d w (!j) i,z⟫)
    (by intro i; simp [DirectSim.scale,FrameCleanRef.shared,highFactor])

theorem switched_take (z : Space n) :
    switched d w j a c₀ z = take (parts d w (!j))
      (fun i => highFactor d w a c₀ i * ⟪FrameLabel.direct d w j i,z⟫) := by
  exact take_diag _ (DirectSim.scale d w j a c₀) (highFactor d w a c₀)
    (fun i => ⟪FrameLabel.direct d w j i,z⟫)
    (by intro i; simp [DirectSim.scale,FrameCleanRef.shared,highFactor])

def switchedHigh (z : Space n) := take (parts d w j)
  (fun i => highFactor d w a c₀ i * ⟪FrameLabel.direct d w (!j) i,z⟫)

variable (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d' : Planes.Decomposition (low x v.g) (low y v.g))
    (u : ℝ) {δ : ℝ}

local notation "w₀" => width k v.g
local notation "A" => weak d' w₀ (!j)
local notation "T" => parts d' w₀ (!j)
local notation "U" => parts d' w₀ j
local notation "a₀" => dA k v b
local notation "e" => FrameLabel.direct d' w₀ (!j)
local notation "Y" => own x y j

theorem route_signal (hv : Valid v δ) (i : (Y).I) :
    route d' w₀ j a₀ u
      (weakSignal d' w₀ j ((Y).X i), highSignal d' w₀ j a₀ (dE v b) ((Y).X i)) =
    (newFirst x y k v d' j u i, u • switchedHigh d' w₀ j a₀ (dE v b) ((Y).X i)) := by
  let z := (Y).X i
  let h := fun r => ⟪(e) r,z⟫
  have hw : weakSignal d' w₀ j z = take (weak d' w₀ j) h := rfl
  have hn : newFirst x y k v d' j u i = take A (fun r => u * (c r.1.val * h r)) := by
    ext r
    let l := (Fintype.equivFin A).symm r
    change u * (C x y k v d' j (project (axes x y k v d' j) A z)) r = _
    erw [C, diagonal_apply]
    have hc := cosine_eq x y k v d' (!j) l.val l.property
    change u * (cosine x y k v d' (!j) l.val * h l.val) = u * (c l.val.1.val * h l.val)
    rw [hc]
  rw [hn,high_take,switchedHigh,take_smul]
  apply Prod.ext <;> simp only [route]
  · apply take_congr
    intro r hr
    rw [get_take _ _ _ (private_high d' w₀ j hr)]
    have ht : tag d' w₀ r ≠ (true,true) := by rw [(mem_filter.mp hr).2]; cases j <;> decide
    rw [highFactor, ite_eq_right ht]
    change u / a₀ * c r.1.val * (a₀ * h r) = _
    have ha := dA_pos k v b hv
    field_simp
  · apply take_congr
    intro r hr
    rcases shared_or_private d' w₀ j r hr with ⟨ht,hh⟩|⟨ht,hh⟩
    · rw [ite_eq_left ht,get_take _ _ _ hh]
    · rw [ite_eq_right ht,highFactor,ite_eq_right ht]
      change u * a₀ * get (weak d' w₀ j) (weakSignal d' w₀ j z) r = u * (a₀ * h r)
      rw [hw,get_take _ _ _ hh,mul_assoc]

end Six.CrossWeak
