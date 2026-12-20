import RenewableSelfRevision.Supply.Excursions

/-! Only finite entrance matrices are compared. Indices of first
resets start at zero for a reset on the first step. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical

structure Family (T : Type) [Fintype T] where
  S : ℕ → Type
  [finite : ∀ M, Fintype (S M)]
  chart : ∀ M, Reset (S M) T
  kernel : ℕ → Matrix T T ℝ
  below : ∀ M k i j, (chart M).first k i j ≤ kernel k i j
  fit : ∀ k, ∀ᶠ M in atTop, (chart M).first k = kernel k
  bound : ∀ M, rho (chart M).matrix ≤ 1

attribute [instance] Family.finite
namespace Family
variable {T : Type} [Fintype T] (D : Family T) {z t : ℝ} {n : ℕ}

def trial (z : ℝ) (n : ℕ) := ∑ k ∈ range n, z^(k+1) • D.kernel k
def passes (z : ℝ) := ∃ n, 1 < rho (D.trial z n)
def quiet (M : ℕ) := rho (D.chart M).N
def primary (M : ℕ) := rho (D.chart M).matrix
def d₀ := sSup (Set.range D.quiet)
def tests : Set ℝ := insert 0 {t | 0 < t ∧ D.passes t⁻¹}
def d₁ := sSup D.tests
def rate := sSup (Set.range D.primary)

theorem nonnegative (k : ℕ) : NN (D.kernel k) :=
  fun i j => ((D.chart 0).first_nn k i j).trans (D.below _ _ _ _)

theorem pos_trial (hz : 0 ≤ z) (n : ℕ) : NN (D.trial z n) := by
  intro i j
  rw [trial,Matrix.sum_apply]
  exact sum_nonneg fun k _ => mul_nonneg (pow_nonneg hz _) (D.nonnegative k i j)

theorem order (hz : 0 ≤ z) (ht : z ≤ t) (n : ℕ) :
    rho (D.trial z n) ≤ rho (D.trial t n) := by
  refine monotone (D.pos_trial hz _) fun i j => ?_
  rw [trial,trial,Matrix.sum_apply,Matrix.sum_apply]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hz ht _) (D.nonnegative k i j)

theorem implies (hz : 0 ≤ z) (ht : z ≤ t) (hp : D.passes z) : D.passes t :=
  hp.imp fun n hh => hh.trans_le (D.order hz ht n)

theorem max_test (hz : 0 ≤ z) (M n : ℕ) :
    rho (((D.chart M).price z hz).poly n) ≤ rho (D.trial z n) := by
  refine monotone (((D.chart M).price z hz).poly_nn _) fun i j => ?_
  rw [Reset.polynomial,trial,Matrix.sum_apply,Matrix.sum_apply]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (D.below M k i j) (pow_nonneg hz _)

theorem hits (hz : 0 ≤ z) (n : ℕ) :
    ∀ᶠ M in atTop, ((D.chart M).price z hz).poly n = D.trial z n := by
  have he (k : Fin n) := D.fit k
  filter_upwards [eventually_all.mpr he] with M hm
  rw [Reset.polynomial,trial]
  exact sum_congr rfl fun k hk =>
    congrArg (fun A => z^(k+1) • A) (hm ⟨k,mem_range.mp hk⟩)

theorem realize (ht : 0 < t) (hh : D.passes t⁻¹) : ∃ M, t ≤ D.primary M := by
  obtain ⟨n,hn⟩ := hh
  have hz := (inv_pos.mpr ht).le
  obtain ⟨M,hm⟩ := (D.hits hz n).exists
  rw [←hm] at hn
  have he := Reset.below _ hn
  rw [((D.chart M).priced _ hz).1,le_inv_mul_iff₀ ht,mul_one] at he
  exact ⟨M,he⟩

theorem certify (ht : 0 < t) {M : ℕ} (h : D.quiet M < t) (hu : t < D.primary M) :
    D.passes t⁻¹ := by
  have hz := (inv_pos.mpr ht).le
  have he := (D.chart M).priced _ hz
  have hn : rho ((D.chart M).price _ hz).N < 1 := by
    rw [he.2,inv_mul_lt_iff₀ ht,mul_one]
    exact h
  have hh : 1 < rho ((D.chart M).price _ hz).matrix := by
    rw [he.1,lt_inv_mul_iff₀ ht,mul_one]
    exact hu
  obtain ⟨n,hp⟩ := Reset.above _ hn hh
  exact ⟨n,hp.trans_le (D.max_test hz _ n)⟩

end Family
end RenewableSelfRevision.Supply
