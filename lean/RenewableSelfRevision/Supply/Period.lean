import RenewableSelfRevision.Supply.Coefficients
import RenewableSelfRevision.Sparse.Primitive
import Mathlib.NumberTheory.FrobeniusNumber

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {i j k : S} {m n d : ℕ}

theorem power_join (nn : NN K) (hi : 0 < (K^m) i j) (hj : 0 < (K^n) j k) :
    0 < (K^(m+n)) i k := by
  rw [pow_add,Matrix.mul_apply]
  exact sum_pos' (fun s _ => mul_nonneg (pow_nn nn m _ _) (pow_nn nn n _ _))
    ⟨j,mem_univ _,mul_pos hi hj⟩

theorem block_power (nn : NN K) (o : S) (n : ℕ) (i j : component K o) :
    (block K (component K o)^n) i j = (K^n) i.val j.val := by
  induction n generalizing i j with
  | zero =>
    simp [Matrix.one_apply,Subtype.ext_iff]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    have he (k : component K o) :
        (block K (component K o) ^ n) i k * block K (component K o) k j =
        (K^n) i.val k.val * K k.val j.val := by rw [ih]; rfl
    simp_rw [he]
    rw [←sum_over (component K o) (fun k => (K^n) i.val k * K k j.val)]
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    next hk =>
      rcases (pow_nn nn n i.val k).eq_or_lt with hz|hh
      · simp [←hz]
      rcases (nn k j.val).eq_or_lt with hz|h
      · simp [←hz]
      exact False.elim (hk ⟨i.property.1.trans (pos_reach nn n hh),.head h j.property.2⟩)

def period (K : Matrix S S ℝ) (i : S) : ℕ := Nat.setGcd {n : ℕ | 0 < (K^n) i i}

theorem period_dvd (h : 0 < (K^m) i i) : period K i ∣ m :=
  Nat.setGcd_dvd_of_mem (s:={n : ℕ | 0 < (K^n) i i}) h

theorem period_eq (nn : NN K) (h : j ∈ component K i) : period K i = period K j := by
  have he {i j : S} (h : j ∈ component K i) : period K i ∣ period K j := by
    obtain ⟨a,ha⟩ := reach_pos nn h.1
    obtain ⟨b,hb⟩ := reach_pos nn h.2
    apply Nat.dvd_setGcd_iff.mpr
    intro m hm
    have hu := period_dvd (power_join nn (power_join nn ha (show 0 < (K^m) j j from hm)) hb)
    rw [show a+m+b=a+b+m by omega] at hu
    exact (Nat.dvd_add_right (period_dvd (power_join nn ha hb))).mp hu
  exact Nat.dvd_antisymm (he h) (he (member_symm h))

theorem eventual_return (nn : NN K) (hd : 0 < d) (hp : period K i ∣ d) :
    ∀ᶠ n : ℕ in atTop, 0 < ((K^d)^n) i i := by
  let T : AddSubmonoid ℕ := {
    carrier := {n : ℕ | 0 < (K^n) i i}
    zero_mem' := by simp
    add_mem' := fun hx hy => power_join nn hx hy }
  obtain ⟨m,hm⟩ := Nat.exists_mem_closure_of_ge (T : Set ℕ)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [←pow_mul]
  exact (AddSubmonoid.closure_le.mpr (show (T : Set ℕ) ⊆ T from Set.Subset.rfl))
    (hm _ (hn.trans (Nat.le_mul_of_pos_left _ hd)) (dvd_mul_of_dvd_left hp n))

theorem period_positive (nn : NN K) (hr : 0 < root K i) : 0 < period K i := by
  obtain ⟨v,_,hp,_,he,_⟩ := vectors nn
  have h := he i
  have hh : 0 < rowSum K (component K i) v i := h.symm ▸ mul_pos hr (hp i)
  unfold rowSum at hh
  obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (by
    intro j _; split; exact mul_nonneg (nn _ _) (hp _).le; exact le_rfl)).mp hh
  split at hj
  next h =>
    obtain ⟨m,hm⟩ := reach_pos nn h.2
    have h1 : 0 < (K^1) i j := by simpa using pos_of_mul_pos_left hj (hp j).le
    exact Nat.pos_of_dvd_of_pos (period_dvd (power_join nn h1 hm)) (by omega)
  exact False.elim ((lt_irrefl _) hj)

end RenewableSelfRevision.Supply
