import RenewableSelfRevision.Sparse.Mixing

/-! The centered potential of a finite mixing law. No irreducibility
is assumed. The second probe coefficient is an absolutely convergent sum. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  (Q H : Matrix S S ℝ) (μ f : S → ℝ)

def gap (n : ℕ) := Q ^ n *ᵥ f - (μ ⬝ᵥ f) • (1 : S → ℝ)
def potential (i : S) := ∑' n, gap Q μ f n i
def isolated := μ ⬝ᵥ (H *ᵥ 1)
def paired (n : ℕ) := μ ⬝ᵥ (H *ᵥ (Q ^ n *ᵥ (H *ᵥ 1)))
def correction := ∑' n, (isolated H μ ^ 2 - paired Q H μ n)

variable {Q μ}

theorem Mixing.action (h : Mixing Q μ) (i : S) :
    Tendsto (fun n : ℕ => (Q ^ n *ᵥ f) i) atTop (𝓝 (μ ⬝ᵥ f)) :=
  tendsto_finset_sum univ (fun j _ => (h.limit i j).mul_const (f j))

theorem Mixing.stationary [Nonempty S] (h : Mixing Q μ) : μ ᵥ* Q = μ := by
  let i := Classical.arbitrary S
  funext j
  have ht := (h.limit i j).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique _ ht
  simp only [Function.comp_def,pow_succ,Matrix.mul_apply]
  exact tendsto_finset_sum univ (fun k _ => (h.limit i k).mul_const (Q k j))

theorem Mixing.total [Nonempty S] (h : Mixing Q μ) (hq : Stochastic Q) :
    μ ⬝ᵥ 1 = 1 := by
  let i := Classical.arbitrary S
  apply tendsto_nhds_unique (h.action 1 i)
  simpa only [fun n => (hq.power n).2,Pi.one_apply] using
    (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))

theorem Mixing.nonneg [Nonempty S] (h : Mixing Q μ) (hq : Stochastic Q) : 0 ≤ μ := by
  let i := Classical.arbitrary S
  exact fun j => ge_of_tendsto' (h.limit i j) (fun n => pow_nn hq.1 n i j)

theorem Mixing.harmonic (h : Mixing Q μ) (he : Q *ᵥ f = f) : f = (μ ⬝ᵥ f) • (1 : S → ℝ) := by
  have hp (n : ℕ) : Q ^ n *ᵥ f = f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',←mulVec_mulVec,ih,he]
  funext i
  have ht := h.action f i
  simp only [hp] at ht
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem Mixing.summable (h : Mixing Q μ) (i j : S) :
    Summable fun n : ℕ => (Q ^ n) i j - μ j := by
  obtain ⟨C,q,_,hq,hl,hb⟩ := h
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hl).mul_left C)
    (fun n => by rw [Real.norm_eq_abs]; exact hb n i j)

theorem Mixing.gaps (h : Mixing Q μ) (i : S) :
    HasSum (fun n => gap Q μ f n i) (potential Q μ f i) := by
  have he (n : ℕ) : gap Q μ f n i = ∑ j, ((Q ^ n) i j - μ j) * f j := by
    simp [gap,mulVec,dotProduct,sub_mul,sum_sub_distrib]
  apply Summable.hasSum
  simp only [he]
  exact (hasSum_sum (fun j _ => ((h.summable i j).mul_right (f j)).hasSum)).summable

theorem Mixing.gaps_dot (h : Mixing Q μ) (l : S → ℝ) :
    HasSum (fun n => l ⬝ᵥ gap Q μ f n) (l ⬝ᵥ potential Q μ f) :=
  hasSum_sum (fun j _ => (h.gaps f j).mul_left (l j))

theorem Mixing.center [Nonempty S] (h : Mixing Q μ) (hq : Stochastic Q) :
    μ ⬝ᵥ potential Q μ f = 0 := by
  have hh (n : ℕ) : μ ⬝ᵥ gap Q μ f n = 0 := by
    rw [gap,dotProduct_sub,dotProduct_mulVec,stationary_power h.stationary,dotProduct_smul,
      h.total hq,smul_eq_mul,mul_one,sub_self]
  have ht := h.gaps_dot f μ
  simp only [hh] at ht
  exact ht.unique hasSum_zero

theorem Mixing.poisson (h : Mixing Q μ) (hq : Stochastic Q) :
    potential Q μ f - Q *ᵥ potential Q μ f = f - (μ ⬝ᵥ f) • (1 : S → ℝ) := by
  have hh (n : ℕ) : gap Q μ f (n+1) = Q *ᵥ gap Q μ f n := by
    rw [gap,gap,pow_succ',←mulVec_mulVec,mulVec_sub,mulVec_smul,hq.2]
  funext i
  have ht := (hasSum_nat_add_iff' 1).mpr (h.gaps f i)
  simp only [hh,Finset.sum_range_one] at ht
  have hy : HasSum (fun n => (Q *ᵥ gap Q μ f n) i) ((Q *ᵥ potential Q μ f) i) :=
    h.gaps_dot f (fun j => Q i j)
  have he := ht.unique hy
  rw [show gap Q μ f 0 = f - (μ ⬝ᵥ f) • (1:S → ℝ) by simp [gap]] at he
  rw [Pi.sub_apply,←he,sub_sub_cancel]

theorem Mixing.pairs (h : Mixing Q μ) :
    HasSum (fun n => paired Q H μ n - isolated H μ ^ 2)
      (μ ⬝ᵥ (H *ᵥ potential Q μ (H *ᵥ 1))) := by
  have ht := h.gaps_dot (H *ᵥ 1) (μ ᵥ* H)
  simp only [←dotProduct_mulVec,gap,dotProduct_sub,dotProduct_smul,
    smul_eq_mul] at ht
  simpa only [paired,isolated,pow_two] using ht

theorem Mixing.correction_eq (h : Mixing Q μ) :
    correction Q H μ = -(μ ⬝ᵥ (H *ᵥ potential Q μ (H *ᵥ 1))) := by
  simpa only [neg_sub,correction] using (h.pairs H).neg.tsum_eq

end RenewableSelfRevision.Sparse
