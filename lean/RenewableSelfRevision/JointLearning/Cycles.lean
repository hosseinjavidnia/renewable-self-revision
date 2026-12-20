import RenewableSelfRevision.JointLearning.Consecutive
import RenewableSelfRevision.JointLearning.Ready

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Counting RenewableSelfRevision.Renewal RenewableSelfRevision.Predictor MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Learning RenewableSelfRevision.Response RenewableSelfRevision.Commit
open scoped ENNReal Matrix
variable {θ q ρ r : ℝ} {m : ℕ}

structure Board (m : ℕ) where
  positive : 0 < m
  rate : ℝ
  active : 0 < rate
  θ : ℝ
  q : ℝ
  size : 0 < q
  ρ : ℝ
  supported : ρ ∈ Ioc (0:ℝ) 1
  anchor : V
  old : anchor false = θ
  w : Bool → Four
  b : Bool → Four
  j : Bool → Four
  k : Bool → Four
  score : Fin (m+1) → ℝ
  hj : ∀ i, 0 < gradient (w i) (j i)
  hk : ∀ i, 0 < sign i * gradient (w i) (k i)
  hs : ∀ i, 0 < score i

def afterCommit (B : Board m) (x : Ready m) :=
  Classical.choose (closed B.positive B.active B.supported B.size B.anchor B.old
    B.w B.b B.j B.k B.hj B.hk B.score B.hs x)

theorem persisted (B : Board m) (x : Ready m) :
    let i := x.1
    let y := afterCommit B x
    let α := 2*B.q/|gradient (B.w i) (B.k i)|
    let g := rateRow (B.w i) (B.j i) (B.k i)
    let d := P ((-α) • g)
    let u := (1-B.ρ)*value x.2 + B.ρ*importance A (sketch B.rate) g
    y.1 = !i ∧ axis B.θ B.q i+d = axis B.θ B.q y.1 ∧
    u ≤ value y.2 ∧ value y.2-u < 1/(m:ℝ) ∧
      (∀ v, (∃ z, covariance (B.score y.2*B.rate^2) 0 z = v) ↔ v true = 0) := by
  obtain ⟨h₁,h₂,_,_,_,_,_,_,_,h₃,h₄,h₅,_⟩ :=
    Classical.choose_spec (closed B.positive B.active B.supported B.size B.anchor B.old
      B.w B.b B.j B.k B.hj B.hk B.score B.hs x)
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

structure Schedule (D : ℝ) where
  U : ℝ
  r : ℝ
  a : ℝ
  δ : ℝ
  ζ : ℝ
  L : ℕ
  M : ℕ
  t : ℝ
  x : ℝ
  fit : L*δ+t ≤ D
  pre : 0 < U
  jump : 0 < r
  rate : 0 < a
  interval : 0 < δ
  marks : 0 < ζ
  physical : PaidPath U r a δ ζ L M t x

variable {D a A₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace (Ready m)]
    [MeasurableSingletonClass (Ready m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Kernel (Ready m) (Ready m)} {X : ℕ → Ω → Ready m} {alive : ℕ → Set Ω}
    {M : Matrix (Ready m) (Ready m) ℝ} {u : Ready m → ℝ}

def price (s : Schedule D) := floorValue s.U s.r s.a s.δ s.ζ s.L s.M s.t

theorem renewal (H : Observed μ X alive K M u) (B : Board m) (S : Ready m → Schedule D)
    (hD : 0 ≤ D) (ha : a ≤ A₀)
    (support : ∀ x, poisson (a*D) 0*(S x).x ≤ M x (afterCommit B x)) :
    ∃ x, let c := price (S x)
    0 < c ∧ (∀ y, c ≤ price (S y)) ∧
      (∀ y, (afterCommit B y).1 = !(y.1) ∧ exp (-(a*D))*c ≤ M y (afterCommit B y)) ∧
      ∀ n : ℕ, μ.real (alive n) = finish u (M^n) ∧
        (exp (-(A₀*D))*c)^n ≤ μ.real (alive n) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image univ (price ∘ S) univ_nonempty
  have hh (i : Ready m) : 0 < price (S i) ∧ price (S i) ≤ (S i).x :=
    (S i).physical.bound (S i).pre (S i).jump (S i).rate (S i).interval (S i).marks
  have hy (i : Ready m) : exp (-(a*D))*price (S x) ≤ M i (afterCommit B i) := by
    have h := support i
    simp only [poisson,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] at h
    exact (mul_le_mul_of_nonneg_left ((hx i (mem_univ i)).trans (hh i).2) (exp_pos _).le).trans h
  refine ⟨x,(hh x).1,fun i => hx _ (mem_univ i),fun y => ⟨(persisted B y).1,hy y⟩,
    ?_⟩
  have hd : (inferInstance : DecidableEq (Ready m)) =
      (fun i j => Classical.propDecidable (i=j)) := Subsingleton.elim _ _
  have hw := consecutive H (mul_pos (exp_pos (-(A₀*D))) (hh x).1).le
    (fun i => ⟨afterCommit B i,(mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha hD))) (hh x).1.le).trans (hy i)⟩)
  rw [←hd] at hw
  exact hw

end RenewableSelfRevision.JointLearning



