import RenewableSelfRevision.Supply.Channels

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix Sparse
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {R : ℝ}
  {d : ℕ} {o : S}

theorem reachable_row (nn : NN K) (hr : 0 < R) {i j : S} {k : ℕ}
    (n : ℕ) :
    (unit K R ^ k) i j * row K R n j ≤ row K R (k+n) i := by
  rw [row,row,pow_add,←mulVec_mulVec]
  exact single_le_sum (f:=fun a => (unit K R ^ k) i a * row K R n a)
    (fun a _ => mul_nonneg (pow_nn (unit_nn nn hr) _ _ _) (row_nn nn hr n a)) (mem_univ j)

theorem lead_back (nn : NN K) (hr : 0 < R) (hd : 0 < d)
    {i j : S} (hi : reach K i j) {p : ℕ} (hj : ∀ t, lead (p+1) (sample K R d t j))
    (t : ℕ) (hu : degree (p+1) (sample K R d t i)) : lead (p+1) (sample K R d t i) := by
  obtain ⟨k,hk⟩ := reach_pos nn hi
  let v := d*k+t-k
  have hh : 0 < (unit K R ^ k) i j := by rw [unit_power]; exact div_pos hk (pow_pos hr _)
  apply ((hj v).scale hh).transfer (m:=k) hu
  intro n
  rw [coeff_C_mul,sample,sample,coeff_mk,coeff_mk]
  have hn := Nat.le_mul_of_pos_left k hd
  rw [show d*(n+k)+t=k+(d*n+v) by unfold v; rw [Nat.mul_add]; omega]
  exact reachable_row nn hr _

theorem solve_component (nn : NN K) (hr : 0 < R) (hd : 0 < d)
    (ho : root K o ≤ R) (hp : root K o = R → period K o ∣ d)
    (hs : ∀ j, cross K o j → resolved K R d j) : resolved K R d o := by
  have hu (t : ℕ) (i j : component K o) : degree (depth K R o)
      (coefficients (insideMatrix K R o ^ d) i j * channel K R d t o j) := by
    obtain ⟨a,ha,ha',_⟩ := diagonal_pole nn hd hr ho hp i j
    rw [←depth_split K R o]
    exact degree.product ⟨a,ha',ha⟩ (channel_bound nn hr hs t j)
  let O : component K o := ⟨o,self_mem _ _⟩
  intro t
  have hb : degree (depth K R o) (sample K R d t O.val) := by
    rw [decompose]
    exact degree.sum (hu t O)
  refine ⟨hb,fun h => ?_⟩
  obtain ⟨i,hi⟩ := channel_pos nn hr hs hd h
  have hl (s : ℕ) : lead (depth K R o) (sample K R d s i.val) := by
    rw [decompose]
    apply lead.sum (hu s i) (i:=i)
    rw [←depth_split K R o]
    obtain ⟨a,ha,_,ha'⟩ := diagonal_pole nn hd hr ho hp i i
    exact lead.product ⟨a,ha' rfl,ha⟩ (hi s)
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hp] at hl hb ⊢
  exact lead_back nn hr hd i.property.1 hl t hb

theorem solve_rows (nn : NN K) (hr : 0 < R) (hd : 0 < d)
    (ho : ∀ i, reach K o i → root K i ≤ R)
    (hp : ∀ i, reach K o i → root K i = R → period K i ∣ d) : resolved K R d o := by
  induction n : height K o using Nat.strong_induction_on generalizing o with
  | h n ih =>
    refine solve_component nn hr hd (ho _ .refl) (hp _ .refl) fun j hj => ?_
    have hl := height_lt hj.reaches hj.1
    exact ih _ (hl.trans_eq n) (fun i hi => ho i (hj.reaches.trans hi))
      (fun i hi => hp i (hj.reaches.trans hi)) rfl

end RenewableSelfRevision.Supply
