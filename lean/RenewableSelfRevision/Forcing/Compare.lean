import RenewableSelfRevision.Forcing.Pair

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Markov Markov.Law Perron Perron.Block Reversal Sensitivity

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] {M : Block S A}

def mass (M : Block S A) (o i : S) (x : A) :=
  M.eigen.law.weight o i * M.eigen.q i x

theorem positive (o i : S) (x : A) : 0 < mass M o i x ↔ 0 < M.p i x :=
  (mul_pos_iff_of_pos_left (M.eigen.law.weight_pos _ _)).trans (M.eigen.q_pos _ _)

theorem zero {i : S} {x : A} (o : S) (h : ¬ 0 < M.p i x) : mass M o i x = 0 :=
  le_antisymm (le_of_not_gt (mt (positive o i x).mp h))
    (mul_nonneg (M.eigen.law.weight_pos _ _).le (M.eigen.q_nonneg i x))

variable (r : Match M M) (o : S)
def Swaps : Prop := ∀ i x, 0 < M.p i x → r.rev (r.rev (i,x)) = (i,x)

theorem entropy (i : S) (x : A) : r.likelihood o i x =
    log (mass M o i x / mass M o (r.rev (i,x)).1 (r.rev (i,x)).2) := by
  simp only [Match.likelihood,Match.back,mass,div_div_eq_mul_div,mul_comm (M.eigen.q i x)]

def current (i : S) (x : A) := innovation (r.likelihood o) o M.eigen.law i x + r.KL o

def test (a : ℝ) (i : S) (x : A) :=
  mass M o i x * score a (r.likelihood o i x) (current r o i x)

def both (a : ℝ) (i : S) (x : A) :=
  test r o a i x + test r o a (r.rev (i,x)).1 (r.rev (i,x)).2

variable {r} {a : ℝ}

theorem pointwise (hr : Swaps r) (ha : 0 < a) (i : S) (x : A) :
    0 ≤ both r o a i x ∧
    (both r o a i x = 0 → 0 < M.p i x → |r.likelihood o i x| = a) := by
  by_cases hp : 0 < M.p i x
  · have hs : r.likelihood o (r.rev (i,x)).1 (r.rev (i,x)).2 = -r.likelihood o i x := by
      rw [entropy,Prod.mk.eta,hr i x hp,entropy,←log_inv,inv_div]
    have hu : current r o (r.rev (i,x)).1 (r.rev (i,x)).2 = -current r o i x := by
      have hh : M.eigen.law.dest (r.rev (i,x)).1 (r.rev (i,x)).2 = i := r.target _ _ hp
      have hd : M.eigen.law.dest i x = M.dest i x := rfl
      simp only [current,innovation,hs,hh,hd,Match.KL]
      rw [r.origin _ _ hp]
      simp only [localMean,Sensitivity.mean]
      ring
    obtain ⟨hl,he⟩ := pair ha ((positive o i x).mpr hp)
      ((positive o _ _).mpr ((r.support i x).mp hp)) (entropy r o i x) (current r o i x)
    unfold both test
    rw [hu,hs]
    exact ⟨hl,fun h _ => he h⟩
  simp [both,test,zero o hp,zero o (mt (r.support i x).mpr hp),hp]

theorem summed (hr : Swaps r) (ha : 0 < a) :
    0 ≤ ∑ i, ∑ x, test r o a i x ∧
    ((∑ i, ∑ x, test r o a i x) = 0 → ∀ i x, 0 < M.p i x → |r.likelihood o i x| = a) := by
  have he : ∑ i, ∑ x, both r o a i x = 2 * ∑ i, ∑ x, test r o a i x := by
    simp only [both,sum_add_distrib,two_mul]
    exact congrArg ((∑ i, ∑ x, test r o a i x) + ·)
      (r.sum _ (test r o a) (fun _ _ => rfl))
  have hl (i : S) (x : A) (_ : x ∈ univ) := (pointwise o hr ha i x).1
  have ht (i : S) (_ : i ∈ univ) := sum_nonneg (hl i)
  constructor
  · linarith only [he,sum_nonneg ht]
  intro hz i x
  rw [hz,mul_zero] at he
  have hi := (sum_eq_zero_iff_of_nonneg ht).mp he i (mem_univ i)
  exact (pointwise o hr ha i x).2 ((sum_eq_zero_iff_of_nonneg (hl i)).mp hi x (mem_univ x))

end RenewableSelfRevision.Forcing
