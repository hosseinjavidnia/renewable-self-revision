import RenewableSelfRevision.Perron.Crossing

/-! Block estimates for a history event with additional state, valid for
all horizons and with no independence assumption on successive blocks. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law
open scoped Topology Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A)

theorem probability_split (F : List A → Prop) (n m : ℕ) (i : S) :
    Q.probability (n+m) i F =
    Q.expect n i (fun v => Q.probability m (Q.last i v) (fun w => F (v++w))) := by
  simp only [probability,expect_split]

theorem probability_prefix {n m : ℕ} (hm : n ≤ m) (F : List A → Prop) (i : S) :
    Q.probability m i (fun v => F (v.take n)) = Q.probability n i F := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact Q.expect_prefix _ _ _ (fun v => if F v then (1:ℝ) else 0)

theorem probability_mul (n : ℕ) (i : S) (F : List A → Prop) (c : ℝ) :
    Q.expect n i (fun v => if F v then c else 0) = Q.probability n i F * c := by
  simp [Law.expect,probability,sum_mul,ite_mul,mul_ite]

variable (E : S → X → List A → Prop) (next : S → X → List A → X)
    (G : S → X → Prop)

def StepLaw : Prop := ∀ i x v w,
  E i x (v++w) ↔ E i x v ∧ E (Q.last i v) (next i x v) w

theorem service_mono (he : StepLaw Q E next) (i : S) (x : X) {n m : ℕ} (h : n ≤ m) :
    Q.probability m i (E i x) ≤ Q.probability n i (E i x) := by
  rw [← probability_prefix Q h]
  refine Q.probability_mono fun w _ hw => ?_
  have h1 := (he i x (w.take n) (w.drop n)).mp (by rwa [List.take_append_drop])
  exact h1.1

theorem restore_power (he : StepLaw Q E next) {N : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hr : ∀ i x, G i x → p ≤
      Q.probability N i (fun v => E i x v ∧ G (Q.last i v) (next i x v)))
    (k : ℕ) (i : S) (x : X) (hx : G i x) :
    p^(k+1) ≤ Q.probability ((k+1)*N) i (E i x) := by
  induction k generalizing i x with
  | zero =>
    rw [zero_add,pow_one,one_mul]
    exact (hr i x hx).trans <| Q.probability_mono (fun _ _ h => h.1)
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm _ N, probability_split,pow_succ']
    have h := mul_le_mul_of_nonneg_right (hr i x hx) (pow_nonneg hp (k+1))
    rw [← probability_mul] at h
    refine h.trans <| Q.expect_mono (fun v _ => ?_)
    split_ifs with hv
    · refine (ih (Q.last i v) (next i x v) hv.2).trans <| Q.probability_mono ?_
      intro w _ hw
      exact (he i x v w).mpr ⟨hv.1,hw⟩
    · exact probability_nonneg _ _ _ _

theorem upper_power (he : StepLaw Q E next) {N : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hg : ∀ i x, G i x → ∀ v, E i x v → G (Q.last i v) (next i x v))
    (hr : ∀ i x, G i x → Q.probability N i (E i x) ≤ p)
    (k : ℕ) (i : S) (x : X) (hx : G i x) :
    Q.probability (k*N) i (E i x) ≤ p^k := by
  induction k generalizing i x with
  | zero =>
    rw [pow_zero]
    exact probability_le_one _ _ _ _
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm _ N, probability_split,pow_succ']
    have h := mul_le_mul_of_nonneg_right (hr i x hx) (pow_nonneg hp k)
    rw [← probability_mul] at h
    refine le_trans (Q.expect_mono ?_) h
    intro v _
    split_ifs with hv
    · refine le_trans (Q.probability_mono ?_) (ih (Q.last i v) (next i x v) (hg i x hx v hv))
      exact fun w _ hw => ((he i x v w).mp hw).2
    · have hnot (w : List A) : ¬ E i x (v++w) := fun h' => hv ((he i x v w).mp h').1
      simp [probability,hnot,Law.expect_const]

theorem lower_rate (he : StepLaw Q E next) {N : ℕ} (hN : 0 < N)
    {c r : ℝ} (hr : 0 ≤ r) (hc : c ≤ r*N)
    (hp : ∀ i x, G i x → exp (-c) ≤
      Q.probability N i (fun v => E i x v ∧ G (Q.last i v) (next i x v)))
    (n : ℕ) (i : S) (x : X) (hx : G i x) :
    exp (-c) * exp (-r*n) ≤ Q.probability n i (E i x) := by
  let k := n/N
  have hn : n ≤ (k+1)*N := (Nat.lt_mul_div_succ n hN).le.trans_eq (Nat.mul_comm _ _)
  have hk : (k:ℝ)*N ≤ n := by exact_mod_cast Nat.div_mul_le_self n N
  refine le_trans ?_ ((restore_power Q E next G he (exp_pos _).le hp k i x hx).trans
    (service_mono Q E next he i x hn))
  rw [← exp_add, ← exp_nat_mul, exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk hr]

theorem upper_rate (he : StepLaw Q E next) {N : ℕ} (hN : 0 < N)
    {d r : ℝ} (hr : 0 ≤ r) (hd : r*N ≤ d)
    (hg : ∀ i x, G i x → ∀ v, E i x v → G (Q.last i v) (next i x v))
    (hp : ∀ i x, G i x → Q.probability N i (E i x) ≤ exp (-d))
    (n : ℕ) (i : S) (x : X) (hx : G i x) :
    Q.probability n i (E i x) ≤ exp d * exp (-r*n) := by
  let k := n/N
  have hn : k*N ≤ n := Nat.div_mul_le_self n N
  have hk : (n:ℝ) ≤ k*N + (N:ℝ) := by exact_mod_cast (Nat.lt_div_mul_add (a := n) hN).le
  refine ((service_mono Q E next he i x hn).trans
    (upper_power Q E next G he (exp_pos _).le hg hp k i x hx)).trans ?_
  rw [← exp_add, ← exp_nat_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk hr]

end RenewableSelfRevision.Perron
