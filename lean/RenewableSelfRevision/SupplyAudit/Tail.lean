import RenewableSelfRevision.Supply.Typed
import RenewableSelfRevision.Supply.Disabled
noncomputable section
namespace RenewableSelfRevision.Supply.Marks
open Finset Matrix Relation Sparse Set Ensemble Filter Topology
open scoped Classical
variable {S T I A : Type} [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]
  [Fintype I] [Fintype A] {W : Matrix S S ℝ} {ν : S → ℝ}
  {E : Matrix S T ℝ} {J : Matrix T T ℝ} {b z r s c κ : ℝ}

theorem joined (W : Matrix S S ℝ) (E : Matrix S T ℝ) (J : Matrix T T ℝ) (n : ℕ) :
    (fromBlocks W E 0 J)^n *ᵥ 1 = Sum.elim (continued W E J n) (J^n *ᵥ 1) := by
  induction n with
  | zero =>
    ext i
    cases i <;> simp [continued]
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,ih,fromBlocks_mulVec,continued,pow_succ',←mulVec_mulVec]
    simp

theorem upper_price (nn : NN W) (hn : positive E) (hj : NN J) (hb : 0 < b)
    (hd : J *ᵥ 1 ≤ b • (1:T → ℝ)) (he : E *ᵥ 1 ≤ 1) (hν : 0 ≤ ν)
    (hr : peak W ν < r) (ha : b < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ν ⬝ᵥ continued W E J n ≤ C*r^n := by
  obtain ⟨B,hB,hmax⟩ := peak_uniform nn hr
  let D := (1+∑ i, ν i)*B
  have hp := hb.trans ha
  have hD : 0 < D := mul_pos
    (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hν i)) hB
  have hv (n : ℕ) : survival W ν n ≤ D*r^n := by
    unfold D
    rw [mul_assoc,add_mul,one_mul,sum_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine sum_le_sum (s:=Finset.univ) fun i _ => ?_
    rcases (show 0 ≤ ν i from hν i).eq_or_lt with hz|hh
    · simp [←hz]
    exact mul_le_mul_of_nonneg_left (hmax n i ⟨_,hh,.refl⟩) hh.le
  have hq := sub_pos.mpr ha
  refine ⟨D+D/(r-b),by positivity,fun n => ?_⟩
  have hx := convolution (k:=0) (L:=survival W ν) hb ha le_rfl hD.le
    (fun m => by simpa using hv m) n
  rw [add_mul]
  exact (service_bounds nn hn hj hb.le hd he hν n).2.trans
    (add_le_add (hv n) (by simpa using hx))

omit [Fintype I] in
theorem cutoff (P : Marked I A) {x : I → S}
    (hw : P.projects x z W) (hz : z ∈ Ioc (0:ℝ) 1) {n m : ℕ} (i : I)
    (hc : 0 ≤ c) (h : 1 ≤ c*z^m) : rare P n m i ≤ c * ((W^n) *ᵥ 1) (x i) := by
  have he := P.pgf hw n i 0 c
  rw [pow_zero,mul_one] at he
  rw [←he]
  apply Marked.mono
  intro k
  split
  next hk => exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.1.le hz.2 hk) hc)
  exact mul_nonneg hc (pow_nonneg hz.1.le _)

theorem few (P : Marked I A) {x : I → S ⊕ T} {ξ : I → ℝ}
    (hw : P.projects x z (fromBlocks W E 0 J)) (hz : z ∈ Ioc (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hen : ∀ F, ξ ⬝ᵥ (F ∘ x) = ν ⬝ᵥ (F ∘ Sum.inl))
    (nn : NN W) (hn : positive E) (hj : NN J) (hb : 0 < b)
    (hd : J *ᵥ 1 ≤ b • (1:T → ℝ)) (he : E *ᵥ 1 ≤ 1) (hν : 0 ≤ ν)
    (hr : peak W ν < r) (ha : b < r) (hc : 0 ≤ c)
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ c^n*z^(m n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ξ ⬝ᵥ rare P n (m n) ≤ C*(c*r)^n := by
  obtain ⟨C,hC,h⟩ := upper_price nn hn hj hb hd he hν hr ha
  refine ⟨C,hC,fun n => ?_⟩
  rw [mul_pow,mul_left_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h n) (pow_nonneg hc n))
  have hi := hen ((fromBlocks W E 0 J)^n *ᵥ 1)
  have heq : ν ⬝ᵥ continued W E J n = ξ ⬝ᵥ (((fromBlocks W E 0 J)^n *ᵥ 1) ∘ x) := by
    rw [hi,joined]; rfl
  rw [heq,dotProduct,dotProduct,mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    (cutoff P hw hz i (pow_nonneg hc _) (hm n)) (hξ i)).trans_eq (mul_left_comm ..)

end RenewableSelfRevision.Supply.Marks
