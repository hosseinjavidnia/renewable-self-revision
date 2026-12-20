import RenewableSelfRevision.Forcing.Theorem

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

variable {A : Type} [Fintype A] {r : ℝ} {M : Block Unit A}

/-- A separate experiment may have a different surviving mass. -/
def one [Nonempty A] (f : A → ℝ) (hp : ∀ x, 0 < f x) : Block Unit A where
  dest _ _ := ()
  p _ := f
  nn _ x := (hp x).le
  live _ := ⟨Classical.arbitrary A,hp _⟩
  reach _ _ := .refl

theorem scalar (hr : ∑ x, M.p () x = r) :
    M.eigen.root = r ∧ ∀ x, M.eigen.law.p () x = M.p () x/r := by
  have he := M.eigen.row ()
  rw [op_apply] at he
  have hv := M.eigen.positive ()
  have h : M.eigen.root = r := by
    apply (mul_left_inj' hv.ne').mp
    rw [←he,←hr,sum_mul]
  refine ⟨h,fun x => ?_⟩
  change M.p () x*M.eigen.v ()/(M.eigen.root*M.eigen.v ()) = _
  rw [h,mul_div_mul_right _ _ hv.ne']

theorem moments (hr : ∑ x, M.p () x = r) (J : Unit → A → ℝ) :
    M.localMean J () = (∑ x, M.p () x * J () x) / r ∧
    covariance J J () M.eigen.law = (∑ x, M.p () x * (J () x)^2) / r -
      (M.localMean J ())^2 := by
  let Q := M.eigen.law
  have hq := (scalar hr).2
  have avg (u : Unit → ℝ) : Q.mean () u = u () := Q.mean_constant () (u ())
  have eval (F : Unit → A → ℝ) :
      ∑ x, Q.p () x * F () x = (∑ x, M.p () x * F () x)/r := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [show Q.p () x = _ from hq x]
    ring
  have hj : M.localMean J () = ∑ x, Q.p () x * J () x := avg (Q.row J)
  refine ⟨hj.trans (eval _),?_⟩
  let z := M.localMean J ()
  have he (x : A) : innovation J () Q () x = J () x - z := by
    rw [innovation,show Q.dest () x = () from rfl,add_sub_cancel_right]
    rfl
  change Q.mean () _ = _
  rw [avg,←eval (fun i x => (J i x)^2)]
  have hh (x : A) : Q.p () x * (innovation J () Q () x * innovation J () Q () x) =
      Q.p () x * J () x ^ 2 - 2*z*(Q.p () x * J () x) + Q.p () x*z^2 := by
    rw [he]; ring
  change (∑ x, Q.p () x * (innovation J () Q () x * innovation J () Q () x)) = _
  simp only [hh,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,
    Q.total,←hj]
  dsimp only [z]
  ring

end RenewableSelfRevision.Forcing
