import Six.SyncJoinClocks
import Six.FineDiagonal
import Six.MMSE

/-! Standardize the heated joint reading in each coordinate. Both
Gaussian inputs use the original ambient space. The second input is
fresh and the first input is shared with the separate observations. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  SyncJoin FineRotation Real
open scoped RealInnerProductSpace

variable {n : ℕ} {ι : Type} (U : ι → Space n)
    (K : Fin n → ℝ) (β : ℝ)

def T (i : Fin n) := 1 + β / K i

def a (i : Fin n) := (√(T K β i))⁻¹

def b (i : Fin n) := √(β/(K i+β))

def star := FineDiagonal.centers (axes n) U (T K β)

def noise := FineRotation.mix (axes n) (a K β) (b K β)

def sample (j : ι) (z : Space n × Space n) := star U K β j + noise K β z

def actual (i : Fin n) (y : Space n) := √(K i+β) * y i

theorem star_apply (j : ι) (i : Fin n) :
    star U K β j i = a K β i * U j i := by
  have he := diag_inner (axes n) (a K β) i (U j)
  simp only [axes,EuclideanSpace.basisFun_inner] at he
  exact he

theorem sample_apply (j : ι) (z : Space n × Space n) (i : Fin n) :
    sample U K β j z i = a K β i * (U j i + z.1 i) + b K β i * z.2 i := by
  have ha := diag_inner (axes n) (a K β) i z.1
  have hb := diag_inner (axes n) (b K β) i z.2
  simp only [axes,EuclideanSpace.basisFun_inner] at ha hb
  simp only [sample,noise,FineRotation.mix,axes,PiLp.add_apply,star_apply,ha,hb,mul_add,add_assoc]

variable [Fintype ι]

def score (p : Law ι) (U : ι → Space n) (K : Fin n → ℝ) (β : ℝ) (i : Fin n) (y : Space n) := ShiftLaw.score p (star U K β) y i / √(K i+β)

def posterior (p : Law ι) (U V : ι → Space n) (K : Fin n → ℝ) (β : ℝ) (i : Fin n) := MMSE.estimate p (star U K β) (fun j => V j i)

def Q (p : Law ι) (U V : ι → Space n) (K : Fin n → ℝ) (β : ℝ) (i : Fin n) (h s : ℝ) (y : Space n) :=
  (1+h) * √(K i) * score p U K β i y -
    h * (actual K β i y - β * score p U K β i y) / √(K i) -
    (s-h) * posterior p U V K β i y

end Six.SyncProject
