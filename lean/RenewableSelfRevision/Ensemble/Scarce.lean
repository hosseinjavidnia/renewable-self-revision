import RenewableSelfRevision.Ensemble.Calls

open Real Set Matrix Finset Filter Topology Relation
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

theorem marked_gap (hl : 2/3 < l) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    NN (T.charged z) ∧ peak (T.charged z) T.ν < ideal b u T.root := by
  let W := reduced T.K T.J ((1-z)*q)
  have hc : (1-z)*q ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos (sub_pos.mpr hz.2) T.hq.1,
      (mul_le_of_le_one_left T.hq.1.le (sub_le_self _ hz.1.le)).trans T.hq.2.le⟩
  have hn : NN W := reduced_nn T.marked T.sub hc.2
  have hh : NN (T.charged z) := by
    intro i j
    rw [charged,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg (mul_pos (sub_pos.mpr T.hu.2) T.hb).le
      (by rw [Matrix.one_apply];split <;> simp)) (mul_nonneg T.hu.1.le (hn i j))
  obtain ⟨r,hr,hr'⟩ := exists_between (strict_discount T.nn T.marked T.sub hc
    (T.hb.trans T.inlet.hv) (T.marking hl))
  obtain ⟨f,hf,h⟩ := majorant hn hr
  have hp := lt_of_le_of_lt (show 0 ≤ peak W T.ν from peak_nn ..) hr
  have hg : ideal b u r < ideal b u T.root :=
    add_lt_add_left (mul_lt_mul_of_pos_left hr' T.hu.1) _
  refine ⟨hh,lt_of_le_of_lt (Supply.upper hh hf
    (add_pos (mul_pos (sub_pos.mpr T.hu.2) T.hb) (mul_pos T.hu.1 hp)).le ?_) hg⟩
  intro i hi
  have ha : active W T.ν i := by
    obtain ⟨j,hj,hij⟩ := hi
    refine ⟨j,hj,?_⟩
    induction hij with
    | refl => exact .refl
    | @tail a b' _ he ih =>
      by_cases h : a = b'
      · subst b'; exact ih
      change 0 < T.charged z a b' at he
      simp [charged,h] at he
      exact ih.tail (pos_of_mul_pos_right he T.hu.1.le)
  rw [charged,Matrix.add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change _ + u*(W *ᵥ f) i ≤ _
  linarith [mul_le_mul_of_nonneg_left (h _ ha) T.hu.1.le]

omit [DecidableEq S] in
theorem avg_row (f : List Flag → S → ℝ) (n : ℕ) :
    avg u q n (fun w => T.ν ⬝ᵥ f w) =
      T.ν ⬝ᵥ fun i => avg u q n (fun w => f w i) := by
  simp only [dotProduct]
  rw [avg_sum u q n (fun i w => T.ν i * f w i)]
  simp only [avg_mul]

def few (m n : ℕ) :=
  avg u q n (fun w => T.ν ⬝ᵥ T.calls (fun j => if j ≤ m then 1 else 0) w 0)

theorem scarce (hl : 2/3 < l) :
    ∃ (m : ℕ) (C r : ℝ), 0 < m ∧ 0 < C ∧ 0 < r ∧ r < ideal b u T.root ∧
    ∀ n : ℕ, T.few (n/m) n ≤ C*r^n := by
  obtain ⟨hn,h⟩ := T.marked_gap hl (z:=1/2) (by norm_num)
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨c,m,hc,hc',hm,hm'⟩ := Marked.slack hr' (z:=1/2) (by norm_num)
  obtain ⟨D,hD,he⟩ := peak_uniform hn hr
  have hp := (peak_nn ..).trans_lt hr
  have ht := (zero_lt_one : (0:ℝ) < 1).trans hc
  have hs : 0 ≤ ∑ i, T.ν i := sum_nonneg fun i _ => T.init i
  refine ⟨m,(1+∑ i, T.ν i)*D,c*r,hm,by positivity,mul_pos ht hp,hc',fun n => ?_⟩
  let f (w) := T.calls (fun j => c^n*(1/2)^j) w 0
  have h₁ : T.few (n/m) n ≤ avg u q n (fun w => T.ν ⬝ᵥ f w) := by
    refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le fun w _ =>
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (T.calls_mono ?_ w 0 i) (T.init i)
    intro k
    split
    · rename_i h
      exact (hm' n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity))
    positivity
  apply h₁.trans
  rw [T.avg_row]
  unfold f
  rw [T.weighted,pow_zero,mul_one,dotProduct_smul,smul_eq_mul,mul_pow c,
    mul_left_comm _ (c^n),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos ht _).le
  rw [add_mul,one_mul,sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine sum_le_sum fun i _ => ?_
  rcases (show 0 ≤ T.ν i from T.init i).eq_or_lt with hz|hi
  · rw [←hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (he n i ⟨i,hi,.refl⟩) hi.le
end RenewableSelfRevision.Ensemble.Machine
