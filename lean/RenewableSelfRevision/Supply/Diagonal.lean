import RenewableSelfRevision.Supply.Spectral

/-! Any strict spectral threshold is detected by a finite diagonal.
The proof permits periodic blocks and zero roots. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {u v : S → ℝ} {r b : ℝ} {i j : S}

theorem super_power (nn : NN K) (hr : 0 ≤ r)
    (hu : ∀ i, active K u i → (K *ᵥ v) i ≤ r*v i) (n : ℕ) (hi : active K u i) :
    ((K ^ n) *ᵥ v) i ≤ r ^ n * v i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec]
    calc
      _ ≤ r^n * (K *ᵥ v) i := by
        rw [mulVec,mulVec,dotProduct,dotProduct,mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [mul_left_comm]
        rcases (nn i j).eq_or_lt with hz|hh
        · simp [←hz]
        exact mul_le_mul_of_nonneg_left (ih (active_next hi (.single hh))) hh.le
      _ ≤ _ := by
        rw [pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu i hi) (pow_nonneg hr n)

theorem diagonal_le (nn : NN K) (hi : active K u i) (n : ℕ) :
    (K^n) i i ≤ peak K u ^ n := by
  have ht := (continuousAt_id (x:=peak K u)).continuousWithinAt (s:=Set.Ioi (peak K u))
  refine ge_of_tendsto (ht.tendsto.pow n) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨v,hv,he⟩ := majorant nn hb
  refine le_of_mul_le_mul_right ?_ (hv i)
  exact (single_le_sum (f:=fun j => (K^n) i j * v j)
    (fun j _ => mul_nonneg (pow_nn nn n _ _) (hv j).le) (mem_univ i)).trans
      (super_power nn ((peak_nn _ _).trans (Set.mem_Ioi.mp hb).le) he n hi)

theorem conduit (nn : NN K) (n m : ℕ) (i j k : S) :
    (K^n) i j * (K^m) j k ≤ (K^(n+m)) i k := by
  rw [pow_add,Matrix.mul_apply]
  exact single_le_sum (f:=fun s => (K^n) i s * (K^m) s k) (fun s _ => mul_nonneg (pow_nn nn n _ _) (pow_nn nn m _ _)) (mem_univ _)

theorem exponential_comparison {a d R : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : ∀ n : ℕ, R^n*a ≤ r^n*d) : R ≤ r := by
  by_contra! hR
  have hd : 0 < d := ha.trans_le (by simpa using h 0)
  have hR' := hr.trans hR
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hd) ((div_lt_one hR').mpr hR)
  rw [div_pow,div_lt_div_iff₀ (pow_pos hR' _) hd,mul_comm a] at hn
  exact hn.not_ge (h n)

theorem detected (nn : NN K) (hr : 0 ≤ r) (hp : r < root K i) :
    ∃ n : ℕ, 0 < n ∧ r^n < (K^n) i i := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  have hb₀ := hr.trans_lt hb
  have hd (n : ℕ) : (K^n) i i ≤ b^n := by
    by_cases hz : n = 0
    · simp [hz]
    exact (h n (Nat.pos_of_ne_zero hz)).trans (pow_le_pow_left₀ hr hb.le _)
  obtain ⟨w,_,hw,_,he,_⟩ := vectors nn
  let v (j) := if j ∈ component K i then w j else 0
  have hv : 0 ≤ v := by
    intro j
    simp [v]
    split; exact (hw _).le; exact le_rfl
  have hs : root K i • v ≤ K *ᵥ v := by
    intro j
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hj : j ∈ component K i
    · have h' := he j
      rw [component_eq hj,root_eq hj] at h'
      rw [show v j = w j from if_pos hj,←h']
      exact le_of_eq (by simp [rowSum,mulVec,dotProduct,v,mul_ite])
    rw [show v j = 0 from if_neg hj,mul_zero]
    exact vec_nn nn hv _
  have bound (j : S) : ∃ c : ℝ, ∀ n : ℕ, (K^n) i j * v j ≤ b^n*c := by
    by_cases hj : j ∈ component K i
    · obtain ⟨m,hm⟩ := reach_pos nn hj.2
      refine ⟨b^m/(K^m) j i*v j,fun n => ?_⟩
      rw [←mul_assoc,←mul_div_assoc,←pow_add]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hm).mpr
        ((conduit nn n m i j i).trans (hd _))) (hv j)
    exact ⟨0,fun _ => by simp [v,hj]⟩
  choose c hc using bound
  have hv' : 0 < v i := by simpa [v,self_mem] using hw i
  apply hb'.not_ge
  apply exponential_comparison (d:=∑ j, c j) hv' hb₀
  intro n
  rw [mul_sum]
  exact le_trans (subvector nn (root_nn K i) hs n i) (sum_le_sum fun j _ => hc j n)

theorem threshold (nn : NN K) (hr : 0 ≤ r) :
    r < peak K u ↔ ∃ i n, active K u i ∧ 0 < n ∧ r^n < (K^n) i i := by
  constructor
  · intro hp
    obtain ⟨i,hi,he⟩ := peak_pos (hr.trans_lt hp)
    obtain ⟨n,hn,hh⟩ := detected nn hr (he.symm ▸ hp)
    exact ⟨i,n,hi,hn,hh⟩
  rintro ⟨i,n,hi,_,hh⟩
  exact lt_of_not_ge fun h => hh.not_ge ((diagonal_le nn hi n).trans
    (pow_le_pow_left₀ (peak_nn _ _) h _))

end RenewableSelfRevision.Supply
