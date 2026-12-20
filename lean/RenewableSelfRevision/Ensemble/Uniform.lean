import RenewableSelfRevision.Ensemble.Machine

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble

theorem single_floor {b u v q : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : b < v) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    u*q*v ≤ one_factor b u v q := by
  let w (i : Bool) : ℝ := if i then 1 else 0
  refine Supply.sub (fun i j => (one_positive hb hu hv hq i j).le) (w:=w) ⟨true,one_pos⟩ ?_
  intro i
  cases i <;> simp [Supply.one,w,mulVec,dotProduct]
  · exact mul_nonneg hb.le hq.1.le
  linarith [mul_nonneg (sub_nonneg.mpr hu.2.le) hb.le]

namespace Machine
variable {S : Type*} [Fintype S] [DecidableEq S] {b u q l D : ℝ} (M : Machine S b u q l D)

omit [DecidableEq S] in
theorem profitable :
    b < one_factor b u l q ∧ one_factor b u l q ≤ M.rate ∧ M.rate ≤ one_factor b u D q ∧
      one_factor b u D q < 1 := by
  have he := M.hl.trans_le M.rates.1
  have hd := he.trans_le M.rates.2
  have hlo := one_gap M.hb M.hu M.hl M.hq
  have hi := one_gap M.hb M.hu hd M.hq
  refine ⟨hlo.1,monotone (fun i j => (one_positive M.hb M.hu M.hl M.hq i j).le)
    (one_mono M.hu.1.le (Ioo_subset_Icc_self M.hq) M.rates.1 _),
    monotone (fun i j => (one_positive M.hb M.hu he M.hq i j).le)
      (one_mono M.hu.1.le (Ioo_subset_Icc_self M.hq) M.rates.2 _),hi.2.trans ?_⟩
  unfold unrestricted
  linarith [M.hD,mul_pos (sub_pos.mpr M.hu.2) (sub_pos.mpr hd)]

theorem full (f : Bool → ℝ) (hf : 0 ≤ f) (n : ℕ) :
    (∑ i, M.ν i)*((Supply.one b u l q ^ n) *ᵥ f) true ≤
      atFull M.ν ⬝ᵥ ((slots M.K b u q ^ n) *ᵥ extend f) ∧
    atFull M.ν ⬝ᵥ ((slots M.K b u q ^ n) *ᵥ extend f) ≤
      (∑ i, M.ν i)*((Supply.one b u D q ^ n) *ᵥ f) true := by
  have h (i : S) := slot_sandwich M.nn M.hb M.hu M.hq M.hl
    (M.hl.trans_le (M.rates.1.trans M.rates.2)) M.row hf n i true
  simp [dotProduct,Fintype.sum_prod_type,atFull,sum_mul]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (M.init i),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (M.init i)⟩

theorem sandwich (n : ℕ) :
    (∑ i, M.ν i)*runs b u l q n true ≤ M.returns n ∧
      M.returns n ≤ (∑ i, M.ν i)*runs b u D q n true := by
  rw [runs_eq,runs_eq]
  exact M.full 1 (fun _ => one_pos.le) n

theorem primary {T : ℕ → ℝ}
    (hl : ∀ n, M.returns n ≤ T n)
    (ht : ∀ n, T n ≤ M.returns n + Supply.exits b M.returns n) :
    powerBounds T M.rate M.degree :=
  service_power M.hb (M.profitable.1.trans_le M.profitable.2.1) M.paid hl ht

end Machine

theorem uniform {b u q l D : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hl : b < l) (hD : b < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {S : Type} [Fintype S] [DecidableEq S] (M : Machine S b u q l D) (n : ℕ),
      c*(∑ i, M.ν i)*one_factor b u l q^n ≤ M.returns n ∧
        M.returns n ≤ C*(∑ i, M.ν i)*one_factor b u D q^n := by
  obtain ⟨c,_,hc,_,h⟩ := scalar hb hu hl hq
  obtain ⟨_,C,_,hC,h'⟩ := scalar hb hu hD hq
  refine ⟨c,C,hc,hC,fun {_} _ _ M n => ?_⟩
  have he : 0 ≤ ∑ i, M.ν i := sum_nonneg fun i _ => M.init i
  rw [mul_comm c,mul_comm C,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (h n true).1 he).trans (M.sandwich n).1,
    (M.sandwich n).2.trans (mul_le_mul_of_nonneg_left (h' n true).2 he)⟩
end RenewableSelfRevision.Ensemble
