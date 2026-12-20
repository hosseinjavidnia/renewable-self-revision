import RenewableSelfRevision.Supply.Discount

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {S : Type*} [Fintype S] {K : Matrix S S ℝ} {ν v : S → ℝ} {r : ℝ}

theorem peak_strict (nn : NN K) (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (hu : ∀ i, active K ν i → (K *ᵥ v) i ≤ r*v i)
    (hs : ∀ i, active K ν i → (K *ᵥ v) i < r*v i ∨ ∃ j, 0 < K i j ∧ (K *ᵥ v) j < r*v j) :
    peak K ν < r := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := peak_pos (hr.trans_le h)
  obtain ⟨w,_,hw,hl⟩ := subvector_on nn i
  rw [←he] at h
  let A := univ.filter (active K ν)
  have hc (j) : j ∈ A ↔ active K ν j := by simp [A]
  obtain ⟨j,hj,hmax⟩ := exists_max_image A (fun j => w j / v j) ⟨i,(hc _).mpr hi⟩
  let c := w j / v j
  have hp : 0 < c := (div_pos hw (hv i)).trans_le (hmax _ ((hc _).mpr hi))
  have ha := (hc _).mp hj
  have eq : c*v j = w j := div_mul_cancel₀ _ (hv _).ne'
  have hu' (k : S) (hk : active K ν k) (t : S) :
      K k t*w t ≤ K k t*(c*v t) := by
    rcases (nn k t).eq_or_lt with hz|hh
    · simp [←hz]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv t)).mp
      (hmax _ ((hc _).mpr (active_next hk (.single hh))))) hh.le
  have hb (k) (hk : active K ν k) : (K *ᵥ w) k ≤ c*((K *ᵥ v) k) := by
    rw [←smul_eq_mul,←Pi.smul_apply,←mulVec_smul]
    exact sum_le_sum (s:=univ) fun t _ => hu' k hk t
  have hs' (k) (hk : active K ν k) (he : (K *ᵥ v) k < r*v k) : w k < c*v k := by
    by_contra! hn
    have hh : 0 < w k := (mul_pos hp (hv k)).trans_le hn
    have ht := (show root K i*w k ≤ (K *ᵥ w) k from hl k).trans (hb k hk)
    have hg := ht.trans_lt (mul_lt_mul_of_pos_left he hp)
    rw [mul_left_comm c] at hg
    exact hg.not_ge (mul_le_mul h hn (mul_pos hp (hv k)).le (hr.trans_le h).le)
  rcases hs j ha with h1|⟨k,hk,h1⟩
  · exact (hs' _ ha h1).ne eq.symm
  have hh : (K *ᵥ w) j < c*(K *ᵥ v) j := by
    rw [←smul_eq_mul,←Pi.smul_apply,←mulVec_smul]
    exact sum_lt_sum (s:=univ) (fun t _ => hu' j ha t)
      ⟨k,mem_univ _,mul_lt_mul_of_pos_left (hs' _ (active_next ha (.single hk)) h1) hk⟩
  have ht := (show root K i*w j ≤ (K *ᵥ w) j from hl j).trans_lt
    (hh.trans_le (mul_le_mul_of_nonneg_left (hu j ha) hp.le))
  rw [mul_left_comm c,eq] at ht
  exact ht.not_ge (mul_le_mul_of_nonneg_right h (eq ▸ (mul_pos hp (hv j)).le))

variable [DecidableEq S]
theorem peak_uniform (nn : NN K) (hr : peak K ν < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ i, active K ν i → ((K^n) *ᵥ 1) i ≤ C*r^n := by
  obtain ⟨v,hv,hu⟩ := majorant nn hr
  obtain ⟨a,ha,ha'⟩ := finite_ratio (fun _ => 1) hv
  obtain ⟨b,hb,hb'⟩ := finite_bound v
  have hh := (peak_nn K ν).trans_lt hr
  refine ⟨a*b,mul_pos ha hb,fun n i hi => ?_⟩
  have he (n : ℕ) (i : S) (hi : active K ν i) :
      ((K^n) *ᵥ 1) i ≤ a*r^n*v i := by
    induction n generalizing i with
    | zero => simpa using ha' i
    | succ n ih =>
      rw [pow_succ',←mulVec_mulVec]
      calc
        _ ≤ (K *ᵥ ((a*r^n) • v)) i := by
          refine sum_le_sum (s:=univ) fun j _ => ?_
          rcases (nn i j).eq_or_lt with hz|hp
          · simp [←hz]
          exact mul_le_mul_of_nonneg_left (ih j (active_next hi (.single hp))) hp.le
        _ ≤ _ := by
          rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,pow_succ]
          exact (mul_le_mul_of_nonneg_left (hu i hi) (by positivity)).trans_eq (by ring)
  exact (he _ i hi).trans ((mul_le_mul_of_nonneg_left (hb' i) (by positivity)).trans_eq (by ring))

end RenewableSelfRevision.Supply
