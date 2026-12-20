import RenewableSelfRevision.Commit.Readout
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Predictor Real Finset

variable {n : ℕ} {δ : ℝ} {I : Type*} [Fintype I]

theorem Device.coverage (D : Device) (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1) :
    1-δ/((n:ℝ)*(n+1)) ≤
      ∑ x : Fin n → D.S, if |D.average x-D.value| ≤ radius δ n then D.probability x else 0 := by
  have hp := ha.1
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 ≤ 2*n*((n:ℝ)+1)/δ := (le_div_iff₀ hp).mpr (by nlinarith [ha.2])
  refine le_trans ?_ (D.concentration hn (r:=radius δ n) (sqrt_nonneg _))
  have hl := log_nonneg he
  have hb : (0:ℝ) < n := by positivity
  rw [radius,sq_sqrt (by positivity),show (n:ℝ)*(2*log (2*n*((n:ℝ)+1)/δ)/n)/2 =
    log (2*n*((n:ℝ)+1)/δ) by field_simp,exp_neg,exp_log (by positivity)]
  exact le_of_eq (by field_simp)

abbrev Data (D : I → Device) (n : ℕ) := (i : I) → Fin n → (D i).S
def covered (D : I → Device) (δ : ℝ) (x : Data D n) :=
  ∀ i, |(D i).average (x i)-(D i).value| ≤ radius δ n

def chance (D : I → Device) (x : Data D n) := ∏ i,(D i).probability (x i)

theorem normalized (D : I → Device) (n : ℕ) : Law (chance D (n:=n)) := by
  refine ⟨fun x => prod_nonneg (fun _ _ => ((D _).normalized n).nn _),?_⟩
  unfold chance
  rw [←Fintype.prod_sum (fun i => (D i).probability (n:=n))]
  simp only [fun i => ((D i).normalized n).sum,prod_const_one]

theorem joint (D : I → Device) (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1) :
    1-Fintype.card I*δ ≤
      ∑ x : Data D n, if covered D δ x then chance D x else 0 := by
  let f := fun i : I => fun x : Fin n → (D i).S =>
    if |(D i).average x-(D i).value| ≤ radius δ n then (D i).probability x else 0
  have hz : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl (i : I) : 1-δ ≤ ∑ z, f i z :=
    le_trans (sub_le_sub_left (div_le_self ha.1.le (by nlinarith : 1 ≤ (n:ℝ)*(n+1))) _)
      ((D i).coverage hn ha)
  have he (x : Data D n) :
      (if covered D δ x then chance D x else 0) = ∏ i,f i (x i) := by
    by_cases h : covered D δ x
    · simp [h,chance,f,show ∀ i, |(D i).average (x i)-(D i).value| ≤ radius δ n from h]
    rw [if_neg h]
    unfold covered at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (Finset.mem_univ i) (by simp [f,hi])).symm
  simp_rw [he]
  rw [←Fintype.prod_sum f]
  refine le_trans ?_ (prod_le_prod (fun _ _ => sub_nonneg.mpr ha.2) (fun i _ => hl i))
  rw [prod_const,card_univ]
  have hw := one_add_mul_le_pow (show (-2:ℝ) ≤ -δ by linarith [ha.2]) (Fintype.card I)
  simpa [sub_eq_add_neg] using hw

theorem attained (D : I → Device) (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1)
    (ht : Fintype.card I*δ < 1) :
    ∃ x : Data D n, covered D δ x ∧ 0 < chance D x := by
  by_contra! h
  have he : ∑ x : Data D n, (if covered D δ x then chance D x else 0) ≤ 0 := by
    apply sum_nonpos
    intro x _
    split
    · exact h x ‹_›
    exact le_rfl
  exact (not_lt.mpr ((joint D hn ha).trans he)) (sub_pos.mpr ht)

end RenewableSelfRevision.Commit
