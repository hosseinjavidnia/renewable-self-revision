import RenewableSelfRevision.Ensemble.Dominance
import RenewableSelfRevision.Supply.Critical

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

/-- b is the actual passive value. v is the accessible powered root. -/
structure Law (b u q v : ℝ) : Prop where
  hb : 0 < b
  hu : u ∈ Set.Ioo (0:ℝ) 1
  hq : q ∈ Set.Ioo (0:ℝ) 1
  hv : b < v

variable {b u q v r : ℝ} {M i n : ℕ}

theorem Law.hi (L : Law b u q v) : b < ideal b u v := profitable L.hu.1 L.hv
theorem Law.pos (L : Law b u q v) : 0 < ideal b u v := L.hb.trans L.hi
theorem Law.demand (L : Law b u q v) : Supply.demand b u v ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨L.hu.1.trans (demand_gt L.hb L.hu L.hv).1,(demand_gt L.hb L.hu L.hv).2⟩
theorem Law.up (L : Law b u q v) : 0 < birth b u q :=
  mul_pos (mul_pos (sub_pos.mpr L.hu.2) L.hb) L.hq.1
theorem Law.down (L : Law b u q v) : 0 < debit u q v :=
  mul_pos (mul_pos L.hu.1 (L.hb.trans L.hv)) (sub_pos.mpr L.hq.2)

variable (L : Law b u q v)
include L

theorem compare : birth b u q - debit u q v = ideal b u v * (q-demand b u v) := by
  rw [demand,mul_sub,mul_div_cancel₀ _ L.pos.ne',birth,debit,ideal]
  ring

theorem activity : debit u q v = ideal b u v * demand b u v * (1-q) := by
  rw [demand,mul_div_cancel₀ _ L.pos.ne',debit]

omit L in
theorem expansion (hi : 0 < i) (hm : i ≤ M) (f : ℕ → ℝ) :
    action b u q v M i f = ideal b u v*f i +
      birth b u q*(f (min M (i+1))-f i) - debit u q v*(f i-f (i-1)) := by
  rw [action_pos _ _ _ _ hi hm]
  unfold ideal birth debit rest
  ring

omit L in
def noMiss (M i : ℕ) (w : List Flag) : Prop := uses M i w = offers w

instance (M i : ℕ) (w : List Flag) : Decidable (noMiss M i w) :=
  inferInstanceAs (Decidable (uses M i w = offers w))

def safe (b u q v : ℝ) (M i n : ℕ) :=
  avg u q n (fun w => if noMiss M i w then b^(n-offers w)*v^offers w else 0)

theorem safe_nn (M i n : ℕ) : 0 ≤ safe b u q v M i n := by
  have hb := L.hb
  have hv := L.hb.trans L.hv
  rw [←avg_const u q n 0]
  exact avg_mono L.hu.1.le L.hu.2.le L.hq.1.le L.hq.2.le (fun _ _ => by
    split <;> positivity)

theorem safe_le (M i n : ℕ) : safe b u q v M i n ≤ Supply.scalar b u q v M i n := by
  have hb := L.hb
  have hv := L.hb.trans L.hv
  refine avg_mono L.hu.1.le L.hu.2.le L.hq.1.le L.hq.2.le ?_
  intro w _
  dsimp only
  split
  · rename_i h; rw [show uses M i w = offers w from h]
  positivity

omit L in
theorem safe_step (b u q v : ℝ) (hi : 0 < i) (M n : ℕ) :
    safe b u q v M i (n+1) =
      ∑ a, turn b u q v i a * safe b u q v M (after M i a) n := by
  simp only [safe,avg,turn,mul_assoc]
  refine sum_congr rfl fun a _ => congrArg (flag u q a * ·) ?_
  rw [←avg_mul,←avg_mul]
  refine avg_congr _ _ fun w hw => ?_
  have h := (offers_le w).trans hw.le
  have ht := offer_le a
  have he : take i a = offer a := min_eq_right (by omega)
  simp only [noMiss,uses,offers,he,Nat.add_right_inj]
  split
  · rw [show n+1-(offer a + offers w) = 1-offer a+(n-offers w) by omega,pow_add,pow_add]
    ring
  ring

/-- A profile vanishing at zero gives a lower bound entirely on paths
where even the early withdrawal is covered before the late receipt. -/
theorem subtest (hM : 0 < M) (hr : 0 ≤ r) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (h1 : 0 < f 1) (hf : ∀ i ≤ M, f i ≤ 1)
    (h : ∀ i, 0 < i → i ≤ M → r*f i ≤ action b u q v M i f) :
    r ≤ rho (stock b u q v M) ∧ ∀ i ≤ M, ∀ n : ℕ, f i*r^n ≤ safe b u q v M i n := by
  constructor
  · exact Supply.sub (stock_nn L.hb L.hu L.hq (L.hb.trans L.hv) M)
      (w:=fun i => f i.val) ⟨⟨1,by omega⟩,h1⟩ (fun i => by
        rw [action_eq]
        rcases (Nat.zero_le i.val).eq_or_lt with hz|hh
        · simp [←hz,h0,action,receipt,min_eq_right (show 1 ≤ M from hM)]
          exact (mul_pos L.hb (mul_pos L.hq.1 h1)).le
        exact h _ hh (by omega))
  intro i hi n
  induction n generalizing i with
  | zero => simpa [safe,avg,noMiss,uses,offers] using hf i hi
  | succ n ih =>
    rcases (Nat.zero_le i).eq_or_lt with hz|hh
    · rw [←hz,h0,zero_mul];exact safe_nn L _ _ _
    rw [safe_step b u q v hh,pow_succ',←mul_assoc,mul_comm (f i)]
    refine (mul_le_mul_of_nonneg_right (h i hh hi) (pow_nonneg hr _)).trans ?_
    have he := (action_eq b u q v M ⟨i,by omega⟩ f).symm
    rw [stock_mul] at he
    rw [he,sum_mul]
    exact sum_le_sum fun a _ => (mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (ih _ (min_le_left ..))
        (turn_pos L.hb L.hu L.hq (L.hb.trans L.hv) i a).le)

theorem supertest {c : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (f : ℕ → ℝ)
    (hf : ∀ i ≤ M, c ≤ f i ∧ f i ≤ 1)
    (h : ∀ i ≤ M, action b u q v M i f ≤ r*f i) :
    rho (stock b u q v M) ≤ r ∧
    ∀ i ≤ M, ∀ n : ℕ, Supply.scalar b u q v M i n ≤ c⁻¹*r^n := by
  constructor
  · exact Supply.sup (stock_nn L.hb L.hu L.hq (L.hb.trans L.hv) M)
      (v:=fun i => f i.val) (fun i => hc.trans_le (hf _ (by omega)).1) hr
      (fun i => by rw [action_eq];exact h _ (by omega))
  suffices ∀ i ≤ M, ∀ n : ℕ, Supply.scalar b u q v M i n ≤ c⁻¹*r^n*f i from
    fun i hi n => (this i hi n).trans (mul_le_of_le_one_right (by positivity) (hf _ hi).2)
  intro i hi n
  induction n generalizing i with
  | zero =>
    simp [Supply.scalar,served,avg,uses]
    rw [le_inv_mul_iff₀ hc,mul_one]
    exact (hf i hi).1
  | succ n ih =>
    rw [scalar_step,pow_succ,←mul_assoc c⁻¹,mul_assoc (c⁻¹*r^n)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i hi)
      (show 0 ≤ c⁻¹*r^n by positivity))
    have he := (action_eq b u q v M ⟨i,by omega⟩ f).symm
    rw [stock_mul] at he
    rw [he,mul_sum]
    exact sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (ih _ (min_le_left ..))
      (turn_pos L.hb L.hu L.hq (L.hb.trans L.hv) i a).le).trans_eq (mul_left_comm ..)
end RenewableSelfRevision.Ensemble.Profiles
