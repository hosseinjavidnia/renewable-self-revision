import RenewableSelfRevision.JointLearning.Accepted
import RenewableSelfRevision.JointLearning.Projection

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response RenewableSelfRevision.Commit

abbrev Ready (m : ℕ) := Bool × Fin (m+1)
def sign (e : Bool) : ℝ := if e then 1 else -1
def axis (θ q : ℝ) (e : Bool) := pair θ (sign e*q)

variable {θ q ρ r : ℝ} {m : ℕ}

def value (x : Fin (m+1)) := (x.val:ℝ)/m

theorem finite_ready (m : ℕ) : Fintype.card (Ready m) = 2*(m+1) := by
  simp [Ready]

theorem closed (hm : 0 < m) (hr : 0 < r) (ha : ρ ∈ Ioc (0:ℝ) 1) (hq : 0 < q)
    (anchor : V) (hθ : anchor false = θ)
    (w b j k : Bool → Four)
    (hj : ∀ i, 0 < gradient (w i) (j i))
    (hk : ∀ i, 0 < sign i * gradient (w i) (k i))
    (score : Fin (m+1) → ℝ) (hs : ∀ i, 0 < score i)
    (x : Ready m) :
    let i := x.1
    let base := axis θ q i
    let g := rateRow (w i) (j i) (k i)
    let α := 2*q/|gradient (w i) (k i)|
    let d₀ := (-α) • g
    let d := P d₀
    let T := residual (node 0) (node 5) (anchor-base-d) (d₀-d)
    let T' := residual (node 0) (node 5) (anchor-base-d) 0
    let u := (1-ρ)*value x.2 + ρ*importance A (sketch r) g
    ∃ y : Ready m, y.1 = !i ∧ base+d = axis θ q y.1 ∧
      base+d+T 0 = anchor ∧ base+d+T 5 = base+d₀ ∧ base+d+T 10 = base+d ∧
      base+d+T' 0 = anchor ∧ base+d+T' 10 = axis θ q y.1 ∧
      anchor-base-d = anchor-axis θ q y.1 ∧
      value y.2 ∈ Ioc (0:ℝ) 1 ∧ u ≤ value y.2 ∧ value y.2-u < 1/(m:ℝ) ∧
      (∀ v, (∃ z, covariance (score y.2*r^2) 0 z = v) ↔ v true = 0) ∧
      (∀ C h t (a : ℝ), behaviour C h t (base+a • d) = behaviour C h t base) := by
  intro i base g α d₀ d T T' u
  have hp : |sign i|=1 := by cases i <;> norm_num [sign]
  have hx : (anchor-base) false = 0 := by simp [base,axis,hθ]
  have ht : value x.2 ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold value;positivity,(div_le_one (by positivity : 0 < (m:ℝ))).mpr
      (by exact_mod_cast Nat.lt_succ_iff.mp x.2.isLt)⟩
  have hg : g false ≠ 0 := (hj i).ne'
  obtain ⟨a,h₀,h₁,h₂,h₃⟩ := stored hm ha ht hr hg score hs
  obtain ⟨htrue,hfalse,_,_,_,_,_,hc,hp',ha',hc',hz,hp''⟩ :=
    accepted (w i) (b i) (j i) (k i) base (anchor-base) hp hq rfl hx (hj i) (hk i)
    0 5 10 10 (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
  have he : base + d = axis θ q (!i) := by
    ext z
    cases z
    · exact hfalse
    refine htrue.trans ?_
    cases i <;> norm_num [axis,sign]
  rw [add_sub_cancel] at hp' hc'
  refine ⟨(!i,a),rfl,he,hp',hc,ha',hc',?_,?_,h₀,h₁,h₂,h₃,hp''⟩
  · rw [show T' 10 = 0 from hz,add_zero]
    exact he
  rw [←sub_add_eq_sub_sub,he]

end RenewableSelfRevision.JointLearning
