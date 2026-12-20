import RenewableSelfRevision.Ensemble.Positive
import RenewableSelfRevision.Supply.StockGap

open Finset Matrix Set Real Filter Topology
noncomputable section
namespace RenewableSelfRevision.Ensemble

structure Marked (I A : Type*) where
  p : I → A → ℝ
  next : I → A → I
  mark : I → A → ℕ
  nn : ∀ i a, 0 ≤ p i a
namespace Marked

variable {I A S : Type*} [Fintype A] (P : Marked I A)

def path : ℕ → I → ℕ → (ℕ → ℝ) → ℝ
  | 0,_,j,f => f j
  | n+1,i,j,f => ∑ a, P.p i a * path n (P.next i a) (j+P.mark i a) f

theorem mono (n : ℕ) (i : I) (j : ℕ) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) :
    P.path n i j f ≤ P.path n i j g := by
  induction n generalizing i j with
  | zero => exact h _
  | succ n ih =>
    rw [path,path]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _ _) (P.nn _ _)

theorem sub (n : ℕ) (i : I) (j : ℕ) (f g : ℕ → ℝ) :
    P.path n i j (fun k => f k-g k) = P.path n i j f-P.path n i j g := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [path,ih,mul_sub,sum_sub_distrib]

variable [Fintype S] [DecidableEq S]
def projects (x : I → S) (z : ℝ) (K : Matrix S S ℝ) :=
  ∀ i (f : S → ℝ), ∑ a, P.p i a * z^(P.mark i a) * f (x (P.next i a)) = (K *ᵥ f) (x i)

theorem pgf {x : I → S} {K : Matrix S S ℝ} {z : ℝ} (hp : P.projects x z K)
    (n : ℕ) (i : I) (j : ℕ) (c : ℝ) :
    P.path n i j (fun k => c*z^k) = c*z^j * ((K^n) *ᵥ 1) (x i) := by
  induction n generalizing i j with
  | zero => simp [path]
  | succ n ih =>
    rw [path,pow_succ',←mulVec_mulVec,←hp,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [ih,pow_add]
    ring

def frequent (n : ℕ) (i : I) (m : ℕ) := P.path n i 0 (fun k => if m < k then 1 else 0)

theorem total {x : I → S} {K : Matrix S S ℝ} (hp : P.projects x 1 K) (n : ℕ) (i : I) :
    P.path n i 0 (fun _ => 1) = ((K^n) *ᵥ 1) (x i) := by
  simpa using P.pgf hp n i 0 1

theorem discount {x : I → S} {K W : Matrix S S ℝ} {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1)
    (hp : P.projects x 1 K) (hw : P.projects x z W) (n : ℕ) (i : I) {m : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (h : 1 ≤ c*z^m) :
    ((K^n) *ᵥ 1) (x i) - c*((W^n) *ᵥ 1) (x i) ≤ P.frequent n i m ∧
    P.frequent n i m ≤ ((K^n) *ᵥ 1) (x i) := by
  rw [←P.total hp n i,show c*((W^n) *ᵥ 1) (x i) = P.path n i 0 (fun k => c*z^k) by
    simp [P.pgf hw],←P.sub,frequent]
  constructor
  · apply mono
    intro k
    split
    · exact sub_le_self _ (mul_nonneg hc (pow_nonneg hz.1.le _))
    exact sub_nonpos.mpr (h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.1.le hz.2 (by omega)) hc))
  apply mono
  intro k
  split <;> simp

open Supply Sparse

theorem many {x : I → S} {K W : Matrix S S ℝ} {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1)
    (hp : P.projects x 1 K) (hw : P.projects x z W)
    (hn : NN K) (hr : ∀ i j, reach K i j) (hn' : NN W) (hr' : ∀ i j, reach W i j)
    [Nonempty S] {c : ℝ} (hc : 1 ≤ c) (h : c*rho W < rho K)
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ c^n*z^(m n)) :
    ∃ a A, 0 < a ∧ 0 < A ∧ ∀ᶠ n in atTop, ∀ i,
      a * rho K^n ≤ P.frequent n i (m n) ∧ P.frequent n i (m n) ≤ A * rho K^n := by
  obtain ⟨a,A,ha,hA,he⟩ := irreducible_power hn hr
  obtain ⟨_,B,_,_,hf⟩ := irreducible_power hn' hr'
  have hc' := zero_le_one.trans hc
  refine ⟨a/2,A,half_pos ha,hA,?_⟩
  filter_upwards [suppress (K:=B) (mul_nonneg hc' (peak_nn W 1)) h (half_pos ha)] with n ng
  intro i
  have hh := P.discount hz hp hw n i (pow_nonneg hc' n) (hm n)
  have he' := he (x i) n
  have hb := mul_le_mul_of_nonneg_left (hf (x i) n).2 (pow_nonneg hc' n)
  rw [mul_pow] at ng
  exact ⟨le_trans (by linarith only [ng,hb,he'.1]) hh.1, hh.2.trans he'.2⟩

theorem slack {r s : ℝ} (h : s < r) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    ∃ (c : ℝ) (m : ℕ), 1 < c ∧ c*s < r ∧ 0 < m ∧ ∀ n, 1 ≤ c^n*z^(n/m) := by
  obtain ⟨c,hc,hr⟩ := ((show ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c from self_mem_nhdsWithin).and
    ((continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (show id (1:ℝ)*s < r by simpa)))).exists
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually (eventually_ge_atTop (1/z)))).exists
  refine ⟨c,m,hc,hr,hm,fun n => ?_⟩
  have ht := one_le_pow₀ ((div_le_iff₀ hz.1).mp he) (n:=n/m)
  rw [mul_pow,←pow_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc.le (Nat.mul_div_le _ _)) (pow_nonneg hz.1.le _))
end Marked
end RenewableSelfRevision.Ensemble
