import RenewableSelfRevision.Supply.Sufficient

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (b u q : ℝ)

def slots : Matrix (Bool × S) (Bool × S) ℝ :=
  of fun x y =>
    if x.1 then
      if y.1 then (if x.2 = y.2 then (1-u)*b else 0)+u*q*K x.2 y.2
      else u*(1-q)*K x.2 y.2
    else if x.2 = y.2 then b * coin q y.1 else 0

def extend (f : Bool → ℝ) (x : Bool × S) := f x.1

theorem slots_mul (F : Bool × S → ℝ) (i : S) (h : Bool) :
    (slots K b u q *ᵥ F) (h,i) =
      if h then (1-u)*b*F (true,i) + u*q*(K *ᵥ fun j => F (true,j)) i +
        u*(1-q)*(K *ᵥ fun j => F (false,j)) i
      else b*q*F (true,i) + b*(1-q)*F (false,i) := by
  rw [slots,mulVec,dotProduct,Fintype.sum_prod_type]
  cases h <;> simp [coin,ite_mul,add_mul,sum_add_distrib,mul_assoc,mulVec,dotProduct,mul_sum]

theorem slots_extend (f : Bool → ℝ) (i : S) (h : Bool) :
    (slots K b u q *ᵥ extend (S:=S) f) (h,i) =
      (one b u ((K *ᵥ 1) i) q *ᵥ f) h := by
  rw [slots_mul]
  cases h <;> simp [one,extend,mulVec,dotProduct,←sum_mul]; ring

variable {K b u q} {l v : ℝ}

omit [Fintype S] in
theorem slots_nn (nn : NN K) (hb : 0 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) : NN (slots K b u q) := by
  intro i j
  have h := nn i.2 j.2
  have h1 := mul_nonneg (sub_nonneg.mpr hu.2) hb
  have h2 := mul_nonneg (mul_nonneg hu.1 hq.1) h
  have h3 := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hq.2)) h
  have h4 := mul_nonneg hb (coin_nn hq.1 hq.2 j.1)
  rw [slots,of_apply]
  split_ifs <;> linarith

theorem one_mono (hu : 0 ≤ u) (hq : q ∈ Set.Icc (0:ℝ) 1) (hl : l ≤ v) (b : ℝ) :
    ∀ i j, one b u l q i j ≤ one b u v q i j := by
  intro i j
  rw [one,one,of_apply,of_apply]
  split_ifs
  · exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hu) hq.1) _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hu) (sub_nonneg.mpr hq.2)
  all_goals exact le_rfl

theorem slot_sandwich (nn : NN K) (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hl : b < l) (hv : b < v)
    (hK : ∀ i, l ≤ (K *ᵥ 1) i ∧ (K *ᵥ 1) i ≤ v)
    {f : Bool → ℝ} (hf : 0 ≤ f) (n : ℕ) (i : S) (h : Bool) :
    ((one b u l q ^ n) *ᵥ f) h ≤
      ((slots K b u q ^ n) *ᵥ extend f) (h,i) ∧
    ((slots K b u q ^ n) *ᵥ extend f) (h,i) ≤ ((one b u v q ^ n) *ᵥ f) h := by
  have hu' := Set.Ioo_subset_Icc_self hu
  have hq' := Set.Ioo_subset_Icc_self hq
  have hnn := slots_nn nn hb.le hu' hq'
  have test (h : Bool) {x y : ℝ} (hy : x ≤ y) {g : Bool → ℝ} (hg : 0 ≤ g) :
      (one b u x q *ᵥ g) h ≤ (one b u y q *ᵥ g) h :=
    sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_right (one_mono hu.1.le hq' hy b h j) (hg j)
  induction n generalizing i h with
  | zero => simp [extend]
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ',←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec]
    have h1 : extend (S:=S) ((one b u l q ^ n) *ᵥ f) ≤ (slots K b u q ^ n) *ᵥ extend f :=
      fun x => (ih x.2 x.1).1
    have h2 : (slots K b u q ^ n) *ᵥ extend f ≤ extend (S:=S) ((one b u v q ^ n) *ᵥ f) :=
      fun x => (ih x.2 x.1).2
    refine ⟨le_trans ?_ (monotone_vec hnn h1 _),(monotone_vec hnn h2 _).trans ?_⟩
    · rw [slots_extend]
      exact test h (hK i).1 (vec_nn (pow_nn (fun i j => (one_positive hb hu hl hq i j).le) n) hf)
    · rw [slots_extend]
      exact test h (hK i).2 (vec_nn (pow_nn (fun i j => (one_positive hb hu hv hq i j).le) n) hf)

end RenewableSelfRevision.Supply
