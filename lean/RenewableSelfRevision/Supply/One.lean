import RenewableSelfRevision.Supply.Spectral

/-! Single-slot supply after the actual withdrawal. False is empty,
true is full. Opportunity and receipt are independent in this model. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Real
open scoped Classical

def unrestricted (b u v : ℝ) := (1-u)*b+u*v

def one (b u v q : ℝ) : Matrix Bool Bool ℝ :=
  of fun i j => if i then (if j then (1-u)*b+u*v*q else u*v*(1-q))
    else (if j then b*q else b*(1-q))

def one_factor (b u v q : ℝ) := rho (one b u v q)

variable {S : Type*} [Fintype S] {K : Matrix S S ℝ} {a : S → ℝ} {r : ℝ}

theorem eigen (nn : NN K) (hp : ∀ i, 0 < a i) (hr : 0 ≤ r)
    (he : K *ᵥ a = r • a) [Nonempty S] : rho K = r :=
  le_antisymm (sup nn hp hr he.le) (sub nn (by exact ⟨Classical.arbitrary S,hp _⟩) he.ge)

theorem irreducible [Nonempty S] (nn : NN K) (h : ∀ i j, reach K i j) :
    ∃ a l : S → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < l i) ∧
      K *ᵥ a = rho K • a ∧ l ᵥ* K = rho K • l := by
  obtain ⟨a,l,hp,hl,he,hf⟩ := irreducible_vectors nn h
  have hr := eigen nn hp (show 0 ≤ radius K from ENNReal.toReal_nonneg) he
  exact ⟨a,l,hp,hl,hr.symm ▸ he,hr.symm ▸ hf⟩

theorem strict_rows [Nonempty S] (nn : NN K) (h : ∀ i j, reach K i j)
    (hl : ∀ i, r ≤ (K *ᵥ 1) i) (hs : ∃ i, r < (K *ᵥ 1) i) :
    r < rho K := by
  obtain ⟨_,l,_,hp,_,he⟩ := irreducible nn h
  have hh : l ⬝ᵥ (r • (1 : S → ℝ)) < l ⬝ᵥ (K *ᵥ 1) := by
    obtain ⟨i,hi⟩ := hs
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ?_ (hp i)⟩
    · simpa using hl _
    simpa using hi
  rw [dotProduct_mulVec,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  exact lt_of_mul_lt_mul_right hh (sum_nonneg fun j _ => by simpa using (hp j).le)

theorem strict_ceiling [Nonempty S] (nn : NN K) (h : ∀ i j, reach K i j)
    (hl : ∀ i, (K *ᵥ 1) i ≤ r) (hs : ∃ i, (K *ᵥ 1) i < r) :
    rho K < r := by
  obtain ⟨_,l,_,hp,_,he⟩ := irreducible nn h
  have hh : l ⬝ᵥ (K *ᵥ 1) < l ⬝ᵥ (r • (1 : S → ℝ)) := by
    obtain ⟨i,hi⟩ := hs
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ?_ (hp i)⟩
    · simpa using hl _
    simpa using hi
  rw [dotProduct_mulVec,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  exact lt_of_mul_lt_mul_right hh (sum_nonneg fun j _ => by simpa using (hp j).le)

variable {b u v q : ℝ}

theorem profitable (hu : 0 < u) (hv : b < v) : b < unrestricted b u v := by
  unfold unrestricted
  nlinarith

theorem one_positive (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hv : b < v)
    (hq : q ∈ Ioo (0:ℝ) 1) (i j : Bool) : 0 < one b u v q i j := by
  have h := hb.trans hv
  obtain ⟨hu₀,hu₁⟩ := hu
  obtain ⟨hq₀,hq₁⟩ := hq
  have := sub_pos.mpr hu₁
  have := sub_pos.mpr hq₁
  cases i <;> cases j <;> simp [one] <;> positivity

theorem one_rows (b u v q : ℝ) (i : Bool) :
    (one b u v q *ᵥ 1) i = if i then unrestricted b u v else b := by
  cases i <;> simp [one,unrestricted,mulVec,dotProduct] <;> ring

theorem one_gap (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hv : b < v) (hq : q ∈ Ioo (0:ℝ) 1) :
    b < one_factor b u v q ∧ one_factor b u v q < unrestricted b u v := by
  have nn : NN (one b u v q) := fun i j => (one_positive hb hu hv hq i j).le
  have h (i j) : reach (one b u v q) i j := .single (one_positive hb hu hv hq i j)
  have he := profitable hu.1 hv
  constructor
  · refine strict_rows nn h ?_ ⟨true,by simpa [one_rows] using he⟩
    intro i
    rw [one_rows]; split; exact he.le; exact le_rfl
  refine strict_ceiling nn h ?_ ⟨false,by simpa [one_rows] using he⟩
  intro i
  rw [one_rows]; split; exact le_rfl; exact he.le

end RenewableSelfRevision.Supply
