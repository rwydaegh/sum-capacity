import Six.FrameMeasured
import Six.PilotCharge

/-!
# The label design in the direct frame

In the other sender's basis the low axes carry the pilot coordinates,
and the high axes carry the remaining signal. The latter is a finite
alphabet. Equal projected signals share a single symbol.
-/

noncomputable section
namespace Six.FrameLabel

open Letters.Channel Finset Frames Comparison
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))
    (S : Finset ι)

/-- Coordinates numbered consecutively in a selected part of a basis. -/
def project : Space n →ₗ[ℝ] Space (Fintype.card S) where
  toFun z := WithLp.toLp 2 (fun i => ⟪e ((Fintype.equivFin S).symm i).val, z⟫)
  map_add' x y := by ext; simp [inner_add_right]
  map_smul' c x := by ext; simp [real_inner_smul_right]

theorem project_energy (z : Space n) :
    ‖project e S z‖ ^ 2 = ∑ i ∈ S, ⟪e i, z⟫^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp (Fintype.equivFin S) (fun i => (project e S z i)^2)]
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
  exact S.sum_attach (fun i => ⟪e i, z⟫^2)

variable [DecidableEq ι]

include e in
theorem dimensions :
    Fintype.card (↥(Sᶜ : Finset ι)) + Fintype.card S = n := by
  rw [Fintype.card_coe, Fintype.card_coe, card_compl_add_card]
  simpa [Space] using (Module.finrank_eq_card_basis e.toBasis).symm

theorem orthogonal (z : Space n) :
    ‖project e Sᶜ z‖^2 + ‖project e S z‖^2 = ‖z‖^2 := by
  rw [project_energy, project_energy, add_comm, sum_add_sum_compl, e.sum_sq_inner_right]

section Symbols

variable {m : ℕ} (x : Word n) (p : Space n →ₗ[ℝ] Space m)

def alphabet : Finset (Space m) := univ.image (fun i => p (x.X i))

def code (i : x.I) : Fin (Fintype.card (alphabet x p)) :=
  Fintype.equivFin (alphabet x p) ⟨p (x.X i), mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩

def symbol (i : Fin (Fintype.card (alphabet x p))) : Space m :=
  ((Fintype.equivFin (alphabet x p)).symm i).val

theorem unique : Function.Injective (symbol x p) :=
  Subtype.val_injective.comp (Fintype.equivFin (alphabet x p)).symm.injective

theorem signal (i : x.I) : symbol x p (code x p i) = p (x.X i) := by
  simp [symbol, code]

end Symbols

variable {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference)

/-- High coordinates of the other sender in the matched order. -/
def parts : Finset d.Index :=
  univ.filter (fun i => if j then (tag d w i).1 else (tag d w i).2)

def direct : OrthonormalBasis d.Index ℝ (Space n) :=
  if j then first d w else (Frames.second d).reindex (matching d w).symm

def design : PilotCharge.Design x where
  dimK := Fintype.card (↥((parts d w j)ᶜ : Finset d.Index))
  dimV := Fintype.card (parts d w j)
  count := Fintype.card (alphabet x (project (direct d w j) (parts d w j)))
  pilot := project (direct d w j) (parts d w j)ᶜ
  part := project (direct d w j) (parts d w j)
  dims := dimensions (direct d w j) (parts d w j)
  orthogonal := orthogonal (direct d w j) (parts d w j)
  code := code x _
  symbol := symbol x _
  unique := unique x _
  signal := signal x _
  basis := EuclideanSpace.basisFun (Fin (Fintype.card (parts d w j))) ℝ
  Q i :=
    let b := tag d w ((Fintype.equivFin (parts d w j)).symm i).val
    if b = (true,true) then v.g * v.r else 0

theorem reference (i : Fin (design d w j x v).dimV) :
    (design d w j x v).Q i = 0 ∨ (design d w j x v).Q i = v.g * v.r := by
  simp only [design]
  split <;> simp

/-- The nongeometric estimates with the actual pilot design fixed. -/
structure Facts (k : Constants) (f : Frame) (r t : Row) : Prop where
  second : r.Y ≤ secondRef v f r t - r.Dplus - t.Dplus - r.Dstar + r.info + t.bU + r.err
  clean : r.O = cleanRef v f r - r.Dplus + r.eB - r.D₁ + r.bU
  residual₁ : r.D₁ ≤ k.res * residual v r t
  err : v.a*r.err ≤ 2*v.a*k.θ*f.B + k.fine*Real.sqrt (Real.sqrt v.g)*
    ((r.J+residual v r t+r.R)+(t.J+residual v r t+t.R)+v.g*f.B)
  data : ∃ l : PilotCharge.Labels x k (design d w j x v),
    Nonempty (PilotCharge.Record x k (design d w j x v) l v r t)

theorem facts {k : Constants} {f : Frame} {r t : Row}
    (h : Facts d w j x v k f r t) (hg : 0 < v.g) : PilotCharge.Facts k v f r t x := by
  obtain ⟨l, hl⟩ := h.data
  exact ⟨h.second, h.clean, h.residual₁, h.err, ⟨_, l, hl⟩, hg⟩

end Six.FrameLabel
