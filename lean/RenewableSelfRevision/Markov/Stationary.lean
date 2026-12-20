import RenewableSelfRevision.Markov.Law

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)

def solve := (LinearEquiv.ofBijective (Q.anchor o) (Q.anchor_bijective o)).symm

def mean : (S → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj o).comp (Q.solve o).toLinearMap

theorem solve_left (u : S → ℝ) : Q.solve o (Q.anchor o u) = u :=
  (LinearEquiv.ofBijective (Q.anchor o) (Q.anchor_bijective o)).symm_apply_apply _

theorem solve_right (u : S → ℝ) : Q.anchor o (Q.solve o u) = u :=
  (LinearEquiv.ofBijective (Q.anchor o) (Q.anchor_bijective o)).apply_symm_apply _

theorem mean_apply (u : S → ℝ) : Q.mean o u = Q.solve o u o := rfl

theorem poisson (f : S → ℝ) (i : S) :
    Q.solve o f i - Q.avg (Q.solve o f) i = f i - Q.mean o f := by
  have hh := congrFun (Q.solve_right o f) i
  rw [anchor_eq] at hh
  rw [mean_apply]
  linarith

theorem mean_constant (c : ℝ) : Q.mean o (fun _ => c) = c := by
  have he : Q.anchor o (fun _ => c) = (fun _ => c) := by
    funext j
    rw [anchor_eq,const_avg]
    ring
  rw [mean_apply,← he,solve_left]

theorem invariant (u : S → ℝ) : Q.mean o (Q.avg u) = Q.mean o u := by
  have e : Q.anchor o u = u - Q.avg u + (fun _ => u o) := rfl
  have h : Q.mean o (Q.anchor o u) = u o := by rw [mean_apply,solve_left]
  rw [e,map_add,map_sub,mean_constant] at h
  linarith

theorem mean_strict {f : S → ℝ} (h : ∀ i, 0 ≤ f i) (j : S) (hj : 0 < f j) :
    0 < Q.mean o f := by
  have h' : ∀ i, 0 ≤ Q.anchor o (Q.solve o f) i := by rw [solve_right]; exact h
  refine (Q.anchor_nonneg o _ h').lt_of_ne fun hz => ?_
  have hu := Q.anchor_vanish o _ h' hz.symm
  have hh := Q.solve_right o f
  rw [hu,map_zero] at hh
  rw [← hh] at hj
  exact lt_irrefl _ hj

theorem unique_mean {w : (S → ℝ) →ₗ[ℝ] ℝ} (h : ∀ u, w (Q.avg u) = w u)
    (hc : ∀ c, w (fun _ => c) = c) : w = Q.mean o := by
  apply LinearMap.ext
  intro u
  have e : Q.solve o u - Q.avg (Q.solve o u) = u - (fun _ => Q.mean o u) :=
    funext (Q.poisson o u)
  have he := congrArg w e
  rw [map_sub,map_sub,h,hc] at he
  linarith

theorem mean_same (i : S) : Q.mean i = Q.mean o :=
  Q.unique_mean o (Q.invariant i) (Q.mean_constant i)

def point (j i : S) : ℝ := if j = i then 1 else 0
def weight (j : S) := Q.mean o (point j)

theorem weight_pos (j : S) : 0 < Q.weight o j :=
  Q.mean_strict o (fun i => by simp [point]; split <;> norm_num) j (by simp [point])

theorem mean_weight (u : S → ℝ) : Q.mean o u = ∑ j, Q.weight o j * u j := by
  have hd : u = ∑ j, u j • (point j : S → ℝ) := by
    funext i
    simp [sum_apply,point]
  conv_lhs => rw [hd,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem weight_sum : ∑ j, Q.weight o j = 1 := by
  simpa using (Q.mean_weight o (fun _ => 1)).symm.trans (Q.mean_constant o 1)

theorem stationary (j : S) :
    ∑ i, Q.weight o i * ∑ a, Q.p i a * (if Q.dest i a = j then 1 else 0) = Q.weight o j := by
  have h := Q.invariant o (point j)
  rw [mean_weight] at h
  simpa only [avg,point,weight,show ∀ x : S, (x = j) = (j = x) from fun _ => propext eq_comm] using h

/-- Unique solution with zero stationary mean. -/
theorem centered_solution {f : S → ℝ} (hf : Q.mean o f = 0) :
    ∃! u : S → ℝ, Q.mean o u = 0 ∧ ∀ i, u i - Q.avg u i = f i := by
  let v := Q.solve o f
  let c := Q.mean o v
  let u := v - (fun _ => c)
  have hu : Q.mean o u = 0 := by rw [show u = _ from rfl,map_sub,mean_constant]; exact sub_self _
  have sub (w : S → ℝ) (a : ℝ) (i : S) :
      Q.avg (w - (fun _ => a)) i = Q.avg w i - a := by
    simp [avg,mul_sub,sum_sub_distrib,← sum_mul,Q.total]
  have eq (i : S) : u i - Q.avg u i = f i := by
    unfold u
    rw [sub,Pi.sub_apply]
    have h := Q.poisson o f i
    rw [hf] at h
    unfold v
    linarith
  refine ⟨u, ⟨hu, eq⟩, ?_⟩
  rintro w ⟨hw,he⟩
  have id (r : S → ℝ) (hr : ∀ i, r i - Q.avg r i = f i) :
      r - (fun _ => r o) = v := by
    apply (Q.anchor_bijective o).injective
    unfold v
    rw [solve_right]
    funext i
    rw [anchor_eq,sub,Pi.sub_apply,Pi.sub_apply]
    linarith [hr i]
  have ee := (id w he).trans (id u eq).symm
  have ce := congrArg (Q.mean o) ee
  rw [map_sub,map_sub,hw,hu,mean_constant,mean_constant] at ce
  rw [show w o = u o by linarith] at ee
  exact sub_left_inj.mp ee

end RenewableSelfRevision.Markov.Law
