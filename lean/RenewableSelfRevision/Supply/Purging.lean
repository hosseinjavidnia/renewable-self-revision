import RenewableSelfRevision.Supply.Dry

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E) {M : ℕ}

def clear (M : ℕ) (i : S) : Site S M := (i,0)
def projectState (S : Type) (M : ℕ) : Matrix (Site S M) S ℝ :=
  of fun i j => dirac i.1 j
def fromEmpty (S : Type) (M : ℕ) : Matrix S (Site S M) ℝ :=
  of fun i j => dirac (clear M i) j

theorem projection (v : S → ℝ) :
    projectState S M *ᵥ v = contract M v := by
  ext i
  exact dirac_id i.1 v

theorem insert_empty (v : Site S M → ℝ) (i : S) :
    (fromEmpty S M *ᵥ v) i = v (clear M i) := dirac_id _ _

def flush (M : ℕ) (δ : ℝ) (hd : δ ∈ Set.Icc (0:ℝ) 1) : Reset (Site S M) S where
  N := (1-δ) • D.dry M
  U := δ • (D.dry M * projectState S M)
  V := fromEmpty S M
  hn := scaled (D.dry_nn M) (sub_nonneg.mpr hd.2)
  hu := fun i j => mul_nonneg hd.1 (positive.mul (D.dry_nn M)
    (show positive (projectState S M) from fun k l => dirac_nn k.1 l) i j)
  hv := fun _ j => dirac_nn _ j

variable {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)

theorem flush_eq (M : ℕ) (v : Site S M → ℝ) :
    (D.flush M δ hd).matrix *ᵥ v = (1-δ) • (D.dry M *ᵥ v) +
      δ • (D.dry M *ᵥ (fun i => v (clear M i.1))) := by
  simp only [Reset.matrix,flush,add_mulVec,smul_mulVec,←mulVec_mulVec,projection]
  rw [show contract M (fromEmpty S M *ᵥ v) = (fun i => v (clear M i.1)) by ext; exact insert_empty ..]

theorem dry_row (M : ℕ) (i : Site S M) :
    (D.dry M *ᵥ 1) i = if active i then D.full.out D.full.p i.1 else D.b := by
  rw [dry_eq,apply]
  simp only [D.active_legal,Pi.one_apply,mul_one]
  split
  next h => rw [h]; rfl
  next h =>
    simp only [Bool.not_eq_true] at h
    rw [h]
    have he := D.total i.1
    rw [←one_mul D.b,←he,out,sum_mul]
    exact sum_congr rfl fun e _ => by by_cases hs : D.src e=i.1 <;> simp [menu,hs]

theorem dry_sub (M : ℕ) (i : Site S M) : (D.dry M *ᵥ 1) i ≤ 1 := by
  rw [D.dry_row]
  split
  · rw [←D.total i.1,out,out]
    refine sum_le_sum fun e _ => ?_
    change (if D.src e = _ then D.p e * D.score e else 0) ≤ _
    split
    · exact mul_le_of_le_one_right (D.pos e).le ((D.score_bound _).2.trans D.sub)
    exact le_rfl
  exact D.useful.le.trans D.sub

theorem flush_sub (M : ℕ) : rho (D.flush M δ hd).matrix ≤ 1 := by
  apply Supply.sup (v:=1) (D.flush M δ hd).nn (fun _ => one_pos) one_pos.le
  rw [flush_eq,show (fun i : Site S M => (1:Site S M → ℝ) (clear M i.1)) = 1 from rfl,
    ←add_smul,sub_add_cancel,one_smul,one_smul]
  exact D.dry_sub _

def slice (M k : ℕ) := fromEmpty S M * (D.dry M)^k * projectState S M

theorem first_flush (M k : ℕ) :
    (D.flush M δ hd).first k = (δ*(1-δ)^k) • D.slice M (k+1) := by
  simp only [Reset.first,flush,slice,smul_pow,Matrix.mul_smul,Matrix.smul_mul,pow_succ,
    Matrix.mul_assoc,smul_smul]
  congr! 15

theorem slice_apply (M k : ℕ) (i j : S) :
    D.slice M k i j = ((D.dry M)^k *ᵥ contract M (fun s => dirac s j)) (clear M i) := by
  rw [slice,Matrix.mul_assoc,Matrix.mul_apply]
  simp [fromEmpty,dirac,ite_mul]
  rfl

end RenewableSelfRevision.Supply.Drive
