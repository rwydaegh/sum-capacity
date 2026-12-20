import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-output induction in Lemma 5. The index type can include both
the scale and the projection direction. All comparisons use one filter
so the constants need not depend on the choice of direction. -/
noncomputable section

namespace Letters.MomentRecovery
open Filter Asymptotics Finset

abbrev Profile (T : Type*) := ℕ → T → ℝ

variable {T : Type*} {l : Filter T} {ε : T → ℝ} {a b : ℝ} {k : ℕ}

def UnitMass (X : Profile T) := ∀ t, X 0 t = 1

def Bounded (l : Filter T) (X : Profile T) (k : ℕ) :=
  ∀ j ≤ k, X j =O[l] fun _ => (1 : ℝ)

def Close (l : Filter T) (ε : T → ℝ) (X Y : Profile T) (k : ℕ) :=
  ∀ j ≤ k, (fun t => X j t - Y j t) =O[l] ε

/-- Moments of X + aY for independent scalar X and Y. -/
def mix (a : ℝ) (X Y : Profile T) : Profile T := fun j t =>
  ∑ i ∈ range (j+1), (j.choose i : ℝ) * a^i * (Y i t * X (j-i) t)

def middle (a : ℝ) (X Y : Profile T) (n : ℕ) (t : T) :=
  ∑ i ∈ range n, ((n+1).choose (i+1) : ℝ) * a^(i+1) * (Y (i+1) t * X (n-i) t)

variable {X Y U V Z : Profile T}

theorem mix_unit (hx : UnitMass X) (hy : UnitMass Y) (a : ℝ) :
    UnitMass (mix a X Y) := by
  intro t
  simp [mix,hx t,hy t]

theorem split (hx : UnitMass X) (hy : UnitMass Y) (a : ℝ) (n : ℕ) (t : T) :
    mix a X Y (n+1) t = X (n+1) t + a^(n+1)*Y (n+1) t + middle a X Y n t := by
  unfold mix
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    Nat.sub_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, hx t, hy t, one_mul, mul_one]
  unfold middle
  ring

theorem product {f f' h h' : T → ℝ} (he : ε =O[l] fun _ => (1 : ℝ))
    (hf : (fun t => f t - f' t) =O[l] ε) (hh : (fun t => h t - h' t) =O[l] ε)
    (hu : f' =O[l] fun _ => (1 : ℝ)) (hv : h' =O[l] fun _ => (1 : ℝ)) :
    (fun t => f t * h t - f' t * h' t) =O[l] ε := by
  have hh' : h =O[l] fun _ => (1 : ℝ) :=
    ((hh.trans he).add hv).congr_left fun t => sub_add_cancel _ _
  have h₁ : (fun t => (f t - f' t) * h t) =O[l] ε := by
    simpa only [mul_one] using hf.mul hh'
  have h₂ : (fun t => f' t * (h t - h' t)) =O[l] ε := by
    simpa only [one_mul] using hu.mul hh
  exact (h₁.add h₂).congr_left fun t => by ring

theorem mix_bounded (hu : Bounded l U k) (hv : Bounded l V k) (a : ℝ) :
    Bounded l (mix a U V) k := by
  intro j hj
  unfold mix
  apply IsBigO.fun_sum
  intro i hi
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h := (hv i (hi'.trans hj)).mul (hu (j-i) ((Nat.sub_le _ _).trans hj))
  simpa only [one_mul] using h.const_mul_left ((j.choose i : ℝ)*a^i)

theorem top (he : ε =O[l] fun _ => (1 : ℝ))
    (hx : UnitMass X) (hy : UnitMass Y) (hu : UnitMass U) (hv : UnitMass V)
    (bu : Bounded l U k) (bv : Bounded l V k) {n : ℕ} (hn : n+1 ≤ k)
    (cx : Close l ε X U n) (cy : Close l ε Y V n)
    (hout : Close l ε (mix a X Y) (mix a U V) k) :
    (fun t => (X (n+1) t - U (n+1) t) + a^(n+1) * (Y (n+1) t - V (n+1) t)) =O[l] ε := by
  have hm : (fun t => middle a X Y n t - middle a U V n t) =O[l] ε := by
    simp only [middle, ← sum_sub_distrib, ← mul_sub]
    apply IsBigO.fun_sum
    intro i hi
    have hi' : i+1 ≤ n := mem_range.mp hi
    have hn' : n ≤ k := Nat.le_of_succ_le hn
    exact (product he (cy _ hi') (cx _ (Nat.sub_le n i))
      (bv _ (hi'.trans hn')) (bu _ ((Nat.sub_le n i).trans hn'))).const_mul_left _
  refine ((hout (n+1) hn).sub hm).congr_left fun t => ?_
  rw [split hx hy, split hu hv]
  ring

/-- Remove a common independent additive noise. -/
theorem remove_noise (he : ε =O[l] fun _ => (1 : ℝ))
    (hx : UnitMass X) (hu : UnitMass U) (hz : UnitMass Z)
    (bu : Bounded l U k) (bz : Bounded l Z k)
    (ho : Close l ε (mix 1 X Z) (mix 1 U Z) k) :
    Close l ε X U k := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp only [show X 0 = fun _ => 1 from funext hx, show U 0 = fun _ => 1 from funext hu, sub_self]; exact isBigO_zero _ _
    | succ n =>
      have h : Close l ε X U n := fun i hi =>
        ih i (Nat.lt_succ_of_le hi) ((Nat.le_succ_of_le hi).trans hj)
      have h' : Close l ε Z Z n := fun _ _ => isBigO_refl_left _ _
      simpa only [sub_self,mul_zero,add_zero] using top he hx hz hu hz bu bz hj h h' ho

theorem solve {f h : T → ℝ} (hd : a*b ≠ 1)
    (h₁ : (fun t => f t + a*h t) =O[l] ε) (h₂ : (fun t => h t + b*f t) =O[l] ε) :
    f =O[l] ε := by
  have hn : 1 - a*b ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  refine ((h₁.sub (h₂.const_mul_left a)).const_mul_left ((1-a*b)⁻¹)).congr_left fun t => ?_
  field_simp
  ring

/-- Both output laws include the independent noise. The gains may have
opposite signs. Only their product in absolute value must be below one. -/
theorem recover (he : ε =O[l] fun _ => (1 : ℝ)) (hab : |a*b| < 1)
    (hx : UnitMass X) (hy : UnitMass Y) (hu : UnitMass U) (hv : UnitMass V) (hz : UnitMass Z)
    (bu : Bounded l U k) (bv : Bounded l V k) (bz : Bounded l Z k)
    (h₁ : Close l ε (mix 1 (mix a X Y) Z) (mix 1 (mix a U V) Z) k)
    (h₂ : Close l ε (mix 1 (mix b Y X) Z) (mix 1 (mix b V U) Z) k) :
    Close l ε X U k ∧ Close l ε Y V k := by
  have ho := remove_noise he (mix_unit hx hy a) (mix_unit hu hv a) hz (mix_bounded bu bv a) bz h₁
  have hp := remove_noise he (mix_unit hy hx b) (mix_unit hv hu b) hz (mix_bounded bv bu b) bz h₂
  suffices hh : ∀ j ≤ k, (fun t => X j t - U j t) =O[l] ε ∧
      (fun t => Y j t - V j t) =O[l] ε from
    ⟨fun j hj => (hh j hj).1,fun j hj => (hh j hj).2⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp only [show X 0 = fun _ => 1 from funext hx, show U 0 = fun _ => 1 from funext hu, show Y 0 = fun _ => 1 from funext hy, show V 0 = fun _ => 1 from funext hv, sub_self]; exact ⟨isBigO_zero _ _,isBigO_zero _ _⟩
    | succ n =>
      have cx : Close l ε X U n := fun i hi =>
        (ih i (Nat.lt_succ_of_le hi) ((Nat.le_succ_of_le hi).trans hj)).1
      have cy : Close l ε Y V n := fun i hi =>
        (ih i (Nat.lt_succ_of_le hi) ((Nat.le_succ_of_le hi).trans hj)).2
      have h := top he hx hy hu hv bu bv hj cx cy ho
      have h' := top he hy hx hv hu bv bu hj cy cx hp
      have hd : a^(n+1)*b^(n+1) ≠ 1 := by
        rw [← mul_pow]
        have hl := pow_lt_one₀ (abs_nonneg _) hab (Nat.succ_ne_zero n)
        rw [← abs_pow] at hl
        exact (abs_lt.mp hl).2.ne
      exact ⟨solve hd h h',solve (by rw [mul_comm]; exact hd) h' h⟩

end Letters.MomentRecovery
