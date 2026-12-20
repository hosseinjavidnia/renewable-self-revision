import RenewableSelfRevision.Perron.Drift

/-! Uniform mark deficit on a finite menu of strict substitutions.
Rows are normalized by the original positive right vector and root.
A Poisson potential corrects the center at every reference row. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Markov Markov.Law Finset Filter Real Topology
open scoped Classical

structure Options (S A M : Type*) [Fintype A] where
  Q : Law S A
  J : S → A → ℝ
  p : S → Option M → A → ℝ
  dest : S → Option M → A → S
  mark : S → Option M → A → ℝ
  nn : ∀ i m a, 0 ≤ p i m a
  ref : ∀ i a, p i none a = Q.p i a
  next : ∀ i a, dest i none a = Q.dest i a
  current : ∀ i a, mark i none a = J i a
  strict : ∀ i m, ∑ a, p i (some m) a < 1

namespace Options
variable {S A M : Type*} [Fintype A] [Fintype S] (D : Options S A M) (o : S) {r : ℝ}

def pot := D.Q.solve o (D.Q.row D.J)

def coef (r : ℝ) (i : S) (m : Option M) (a : A) :=
  r - D.mark i m a + D.pot o i - D.pot o (D.dest i m a)

def test (r : ℝ) (i : S) (m : Option M) (s : ℝ) :=
  ∑ a, D.p i m a * exp (s * D.coef o r i m a)

theorem slope (r : ℝ) (i : S) (m : Option M) : HasDerivAt (D.test o r i m)
    (∑ a, D.p i m a * D.coef o r i m a) 0 := by
  let f (a : A) (s : ℝ) := D.p i m a * exp (s*D.coef o r i m a)
  have he : D.test o r i m = ∑ a, f a := by ext; simp [test,f]
  rw [he]
  refine HasDerivAt.sum (fun a _ => ?_)
  simpa only [f,zero_mul,exp_zero,one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (D.coef o r i m a)).exp.const_mul (D.p i m a))

theorem main_slope (r : ℝ) (i : S) : HasDerivAt (D.test o r i none)
    (r - D.Q.mean o (D.Q.row D.J)) 0 := by
  have he := D.Q.poisson o (D.Q.row D.J) i
  have hm : ∑ a, D.p i none a * D.coef o r i none a =
      r - D.Q.mean o (D.Q.row D.J) := by
    simp only [coef,ref,next,current,pot,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      ←sum_mul,D.Q.total,one_mul]
    rw [←show D.Q.row D.J i = ∑ a, D.Q.p i a * D.J i a by simp [row,smul_eq_mul],
      ←show D.Q.avg (D.Q.solve o (D.Q.row D.J)) i =
        ∑ a, D.Q.p i a * D.Q.solve o (D.Q.row D.J) (D.Q.dest i a) by rfl]
    linarith
  rw [←hm]
  exact D.slope o r i none

theorem drops (hr : r < D.Q.mean o (D.Q.row D.J)) (i : S) (m : Option M) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), D.test o r i m s < 1 := by
  cases m with
  | none =>
    have hh := (D.main_slope o r i).tendsto_slope_zero_right.eventually_lt_const
      (sub_neg.mpr hr)
    filter_upwards [hh,self_mem_nhdsWithin] with s h hs
    have hz : D.test o r i none 0 = 1 := by simp [test,ref,D.Q.total]
    rw [zero_add,hz,smul_eq_mul] at h
    exact sub_neg.mp (neg_of_mul_neg_right h (inv_nonneg.mpr (le_of_lt (show 0 < s from hs))))
  | some m =>
    have hh : D.test o r i (some m) 0 < 1 := by simpa [test] using D.strict i m
    exact ((D.slope o r i (some m)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const hh

theorem uniform [Fintype M] (hr : r < D.Q.mean o (D.Q.row D.J)) :
    ∃ s d : ℝ, 0 < s ∧ 0 < d ∧ d < 1 ∧ ∀ i m, D.test o r i m s ≤ d := by
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i m, D.test o r i m s < 1 :=
    eventually_all.mpr fun i => eventually_all.mpr (D.drops o hr i)
  obtain ⟨s,h,hs⟩ := (hh.and self_mem_nhdsWithin).exists
  letI : Nonempty S := ⟨o⟩
  obtain ⟨⟨i,m⟩,hp⟩ := Finite.exists_max fun t : S × Option M => D.test o r t.1 t.2 s
  exact ⟨s,max (1/2) (D.test o r i m s),hs,lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (h i m),fun j k => (hp (j,k)).trans (le_max_right _ _)⟩

end Options
end RenewableSelfRevision.Supply
