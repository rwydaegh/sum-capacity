import Letters.JoinInput
import Letters.Schedule

/-! A common length and an exact realization of a finite schedule.
Each entry receives the same number of channel uses, even if the original
letters have different lengths. The resulting inputs work at every gain. -/
noncomputable section

namespace Letters
namespace Channel

variable {n m N : ℕ}

namespace Concatenation

/-- Concatenation of m independent blocks of length n. The result has
length N. We keep N separate to permit rewriting lengths in the recursion. -/
structure Blocks (m n N : ℕ) where
  pack : (Fin m → Input n) → Input N
  finite : ∀ x, (∀ i, (x i).FiniteAlphabet) → (pack x).FiniteAlphabet
  power : ∀ x, (m : ℝ) * (pack x).power = ∑ i, (x i).power
  rate : ∀ x y a u v, (m : ℝ) * row a (pack x) (pack y) u v =
    ∑ i, row a (x i) (y i) u v

private theorem next {a b c s : ℝ} (hn : 0 < n)
    (hc : (↑(n+m*n) : ℝ) * c = n * a + (↑(m*n) : ℝ) * b)
    (hb : (m:ℝ) * b = s) : (↑(m+1) : ℝ) * c = a + s := by
  push_cast at hc ⊢
  apply mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0)
  linear_combination hc + (n:ℝ) * hb

def blocks (hn : 0 < n) (m : ℕ) (hm : 0 < m) : Blocks m n (m*n) := by
  induction m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.one_mul]
      refine ⟨fun x => x 0,fun _ h => h 0,?_,?_⟩
      · intro x
        simp
      · intro x y a u v
        simp
    | succ k =>
      let h := ih (Nat.succ_pos k)
      have hd : 0 < (k+1)*n := Nat.mul_pos (Nat.succ_pos _) hn
      rw [Nat.succ_mul,Nat.add_comm ((k+1)*n) n]
      refine ⟨fun x => (x 0).join (h.pack (fun i => x i.succ)),?_,?_,?_⟩
      · intro x hx
        exact (hx 0).join (h.finite _ (fun i => hx i.succ))
      · intro x
        rw [Fin.sum_univ_succ]
        exact next hn (Input.power_join _ _ hn hd) (h.power _)
      · intro x y a u v
        rw [Fin.sum_univ_succ]
        exact next hn (row_join a _ _ _ _ u v hn hd) (h.rate _ _ a u v)

end Concatenation

/-- Repetition acts on a single sender. A pair of independently repeated
inputs has the same normalized row at every real gain. -/
structure Copies (n N : ℕ) where
  copy : Input n → Input N
  finite : ∀ x, x.FiniteAlphabet → (copy x).FiniteAlphabet
  power : ∀ x, (copy x).power = x.power
  rate : ∀ a x y i j, row a (copy x) (copy y) i j = row a x y i j

theorem Copies.rows_eq (r : Copies n N) (a b : ℝ) (x y : Input n) :
    rows a b (r.copy x) (r.copy y) = rows a b x y := by
  simp only [rows,r.rate]

/-- Fill any positive multiple of the original length with independent
copies. Neither the alphabet nor the label has to be finite. -/
def repeatTo (hn : 0 < n) (hN : 0 < N) (hd : n ∣ N) : Copies n N := by
  let k := N / n
  have he : k*n = N := Nat.div_mul_cancel hd
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
    exact hN.ne' he.symm
  have C : Concatenation.Blocks k n N := he ▸ Concatenation.blocks hn k hk
  refine ⟨fun x => C.pack (fun _ => x),fun x hx => C.finite _ (fun _ => hx),?_,?_⟩
  · intro x
    apply mul_left_cancel₀ (by positivity : (k : ℝ) ≠ 0)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      C.power (fun _ => x)
  · intro a x y i j
    apply mul_left_cancel₀ (by positivity : (k : ℝ) ≠ 0)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      C.rate (fun _ => x) (fun _ => y) a i j

end Channel

namespace Schedule
open Channel

variable {m d N : ℕ}

/-- Repeat each entry to N uses, then concatenate the m resulting blocks.
All rates and both powers are normalized by the total length mN. -/
theorem realize_at (hm : 0 < m) (f : Fin m → State d) (hN : 0 < N)
    (hd : ∀ i, (f i).n ∣ N) :
    ∃ x y : Input (m*N), x.FiniteAlphabet ∧ y.FiniteAlphabet ∧
      x.power = (∑ i, (f i).x.power) / m ∧ y.power = (∑ i, (f i).y.power) / m ∧
      ∀ a b, rows a b x y = meanRows a b f := by
  let r := fun i => repeatTo (f i).hn hN (hd i)
  let X := fun i => (r i).copy (f i).x
  let Y := fun i => (r i).copy (f i).y
  let C := Concatenation.blocks hN m hm
  have hm' : (m:ℝ) ≠ 0 := by positivity
  refine ⟨C.pack X,C.pack Y,C.finite X (fun i => (r i).finite _ (f i).hx),
    C.finite Y (fun i => (r i).finite _ (f i).hy),?_,?_,?_⟩
  · rw [eq_div_iff hm',mul_comm,C.power]
    exact Finset.sum_congr rfl fun i _ => (r i).power _
  · rw [eq_div_iff hm',mul_comm,C.power]
    exact Finset.sum_congr rfl fun i _ => (r i).power _
  · intro a b
    have h₁ (u v : Bool) : row a (C.pack X) (C.pack Y) u v =
        (∑ i, row a (f i).x (f i).y u v) / m := by
      rw [eq_div_iff hm',mul_comm,C.rate]
      exact Finset.sum_congr rfl fun i _ => (r i).rate _ _ _ _ _
    have h₂ (u v : Bool) : row b (C.pack Y) (C.pack X) u v =
        (∑ i, row b (f i).y (f i).x u v) / m := by
      rw [eq_div_iff hm',mul_comm,C.rate]
      exact Finset.sum_congr rfl fun i _ => (r i).rate _ _ _ _ _
    simp only [meanRows,rows,h₁,h₂]

/-- Every nonempty finite schedule has a one-letter realization.
The factorial is one possible common multiple, independently of the gains. -/
theorem realize (hm : 0 < m) (f : Fin m → State d) :
    ∃ N : ℕ, 0 < N ∧ ∃ x y : Input N, x.FiniteAlphabet ∧ y.FiniteAlphabet ∧
      x.power = (∑ i, (f i).x.power) / m ∧ y.power = (∑ i, (f i).y.power) / m ∧
      ∀ a b, rows a b x y = meanRows a b f :=
  ⟨m * d.factorial,Nat.mul_pos hm (Nat.factorial_pos d),
    realize_at hm f (Nat.factorial_pos d) (fun i => Nat.dvd_factorial (f i).hn (f i).hd)⟩

open MeasureTheory Averaging

variable {a b P Q ε : ℝ} {s : Scheme.{0}}

/-- Replace a feasible public distribution by a single pair of
finite-alphabet inputs. Both mean powers approach the original powers
from within the strict budgets, and all eight rows approach their means. -/
theorem single_full (hs : s ∈ laws a b d) (hp : Feasible s P Q)
    (hP : 0 < P) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ x y : Input n, x.FiniteAlphabet ∧ y.FiniteAlphabet ∧
      x.power < P ∧ y.power < Q ∧
      |x.power - ∫ ω, s.p ω ∂s.μ| < ε ∧ |y.power - ∫ ω, s.q ω ∂s.μ| < ε ∧
      Close (rows a b x y) (average s) ε := by
  obtain ⟨m,hm,f,h₁,h₂,h₃,h₄,hr⟩ := approximate_full hs hp hP hQ hε
  obtain ⟨n,hn,x,y,hx,hy,hpx,hpy,he⟩ := realize hm f
  refine ⟨n,hn,x,y,hx,hy,?_⟩
  rw [hpx,hpy,he]
  exact ⟨h₁,h₂,h₃,h₄,hr⟩

theorem single (hs : s ∈ laws a b d) (hp : Feasible s P Q)
    (hP : 0 < P) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ x y : Input n, x.FiniteAlphabet ∧ y.FiniteAlphabet ∧
      x.power < P ∧ y.power < Q ∧ Close (rows a b x y) (average s) ε := by
  obtain ⟨n,hn,x,y,hx,hy,h₁,h₂,_,_,hr⟩ := single_full hs hp hP hQ hε
  exact ⟨n,hn,x,y,hx,hy,h₁,h₂,hr⟩

section Weighted

variable {ι : Type} [Fintype ι]

/-- Channel-use fractions given by integer multiplicities. Zero
multiplicities are allowed. -/
def weightedMean (w : ι → ℕ) (f : ι → ℝ) :=
  (∑ i, (w i : ℝ) * f i) / ((∑ i, w i : ℕ) : ℝ)

def weightedRows (w : ι → ℕ) (f : ι → State d) (a b : ℝ) : Rows :=
  let r := fun i => rows a b (f i).x (f i).y
  ⟨weightedMean w (fun i => (r i).a₁),weightedMean w (fun i => (r i).b₁),
   weightedMean w (fun i => (r i).c₁),weightedMean w (fun i => (r i).d₁),
   weightedMean w (fun i => (r i).a₂),weightedMean w (fun i => (r i).b₂),
   weightedMean w (fun i => (r i).c₂),weightedMean w (fun i => (r i).d₂)⟩

private theorem weighted_sum (w : ι → ℕ)
    (e : Fin (∑ i, w i) ≃ (Σ i, Fin (w i))) (f : ι → ℝ) :
    (∑ j, f (e j).1) / ((∑ i, w i : ℕ) : ℝ) = weightedMean w f := by
  rw [weightedMean,e.sum_comp (fun j => f j.1),Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Realize rational fractions exactly by enumerating the copies of
each state. The same two input laws work simultaneously for all gains. -/
theorem realize_weighted (w : ι → ℕ) (hw : 0 < ∑ i, w i) (f : ι → State d) :
    ∃ n : ℕ, 0 < n ∧ ∃ x y : Input n, x.FiniteAlphabet ∧ y.FiniteAlphabet ∧
      x.power = weightedMean w (fun i => (f i).x.power) ∧
      y.power = weightedMean w (fun i => (f i).y.power) ∧
      ∀ a b, rows a b x y = weightedRows w f a b := by
  let e : Fin (∑ i, w i) ≃ (Σ i, Fin (w i)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
  obtain ⟨n,hn,x,y,hx,hy,h₁,h₂,hr⟩ := realize hw (fun i => f (e i).1)
  refine ⟨n,hn,x,y,hx,hy,h₁.trans (weighted_sum w e (fun i => (f i).x.power)),
    h₂.trans (weighted_sum w e (fun i => (f i).y.power)),?_⟩
  intro a b
  rw [hr]
  let r := fun i => rows a b (f i).x (f i).y
  have he (g : Rows → ℝ) := weighted_sum w e (fun i => g (r i))
  unfold meanRows weightedRows
  dsimp only
  congr 1
  · exact he Rows.a₁
  · exact he Rows.b₁
  · exact he Rows.c₁
  · exact he Rows.d₁
  · exact he Rows.a₂
  · exact he Rows.b₂
  · exact he Rows.c₂
  · exact he Rows.d₂

end Weighted

end Schedule

end Letters
