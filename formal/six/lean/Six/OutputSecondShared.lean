import Six.ResidualAverage

/-! The shared output on the two posterior tables. Both residuals are
centered within their own classes. Their energies therefore add for
either sign of the physical coefficient. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
open Comparison MeasureTheory Real Finset PilotCharge ResidualPair
open scoped RealInnerProductSpace

section Class

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}
    (p : Law ι) (q : Law κ) (V : ι → Space m) (W : κ → Space m)
    {a g B : ℝ}

theorem shared_class (ha : a^2 = g) :
    ((word p V).join (word q W) a).H g =
      m * log B + ((word p V).energy + g*(word q W).energy + m*g)/B - m -
        joinedD V W a g B p q := by
  have he : joinedD V W a g B p q = ((word p V).join (word q W) a).D g B := by
    rw [joinedD_eq, Word.D_eq_heat]
    rfl
  rw [he, Word.D, Word.energy_join, ha, sub_sub_cancel]

private theorem balance (p : Law ι) (q : Law κ)
    (u : ι → ℝ) (v : κ → ℝ) (D : ι → κ → ℝ) (c t g B : ℝ) :
    (∑ i, ∑ j, (p.prob i * q.prob j) * (c + (u i + g*v j + t)/B - D i j)) =
      c + ((∑ i, p.prob i * u i) + g * (∑ j, q.prob j * v j) + t)/B -
        (∑ i, ∑ j, (p.prob i * q.prob j) * D i j) := by
  have he (i : ι) : (∑ j, p.prob i * q.prob j * u i) = p.prob i * u i := by
    rw [← sum_mul, ← mul_sum, q.total, mul_one]
  have hv (i : ι) : (∑ j, p.prob i * q.prob j * (g*v j)) =
      p.prob i * (g * ∑ j, q.prob j * v j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_div_assoc,
    ← sum_div, he, hv, ← sum_mul, ← mul_sum, q.total, p.total, one_mul, mul_one]

end Class

section Projection

variable {n m : ℕ} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (E : Finset (Fin n)) (h : Fin m ≃ ↥E)
    (p : Law ι) (V : ι → Space n)

theorem read_energy :
    (word p (fun i => ResidualProject.read e E h (V i))).energy =
      ∑ l ∈ E, HeatBlocks.energy e p (center p V) l := by
  let L := ResidualProject.read e E h
  have hc : center p (fun i => L (V i)) = fun i => L (center p V i) := by
    funext i
    simp only [center, map_sub, map_sum, map_smul]
  change (∑ i, p.prob i * ‖center p (fun i => L (V i)) i‖ ^ 2) = _
  rw [hc]
  simp only [L, ResidualProject.read_sq, mul_sum, HeatBlocks.energy]
  rw [sum_comm]

end Projection

section Average

variable {n m : ℕ} (x y : Word n) (k : Constants)
    (d : Design x) (e : Design y) (s : Labels x k d) (l : Labels y k e)
    (E : Finset (Fin d.dimV)) (F : Finset (Fin e.dimV))
    (h : Fin m ≃ ↥E) (h' : Fin m ≃ ↥F) (a g B : ℝ)

local notation "V" => (fun i => ResidualProject.read d.basis E h (d.symbol i))
local notation "W" => (fun i => ResidualProject.read e.basis F h' (e.symbol i))

/-- The entropy of the shared observation, given the two pilots and
both labels, averaged over the labels at the indicated pilot values. -/
def sharedReading (z : Space d.dimK × Space e.dimK) :=
  ∑ i, ∑ j, ((s z.1).weight.prob i * (l z.2).weight.prob j) *
    ((word ((s z.1).post i) V).join (word ((l z.2).post j) W) a).H g

theorem sharedReading_eq (ha : a^2 = g) (z : Space d.dimK × Space e.dimK) :
    sharedReading x y k d e s l E F h h' a g z =
      (m * log B - m) +
        (partEnergy x k d s E z.1 + g * partEnergy y k e l F z.2 + m*g)/B -
          starReading x y k d e s l V W a g B z := by
  unfold sharedReading
  simp_rw [shared_class (B := B) _ _ _ _ ha, read_energy,
    show ∀ u : ℝ, m * log B + u - m = (m * log B - m) + u from fun _ => by ring]
  exact balance (s z.1).weight (l z.2).weight
    (fun i => ∑ r ∈ E, HeatBlocks.energy d.basis ((s z.1).post i)
      (center ((s z.1).post i) d.symbol) r)
    (fun j => ∑ r ∈ F, HeatBlocks.energy e.basis ((l z.2).post j)
      (center ((l z.2).post j) e.symbol) r)
    (fun i j => joinedD V W a g B ((s z.1).post i) ((l z.2).post j)) _ _ _ _

end Average
end Six.OutputSecond
